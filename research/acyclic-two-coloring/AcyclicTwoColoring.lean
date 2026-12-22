import Mathlib
import Target

open Relation

namespace AcyclicTwoColoring

def NoCycles {V : Type} (r : V → V → Prop) : Prop :=
  ∀ x, ¬ TransGen r x x

def coloredArc {V : Type} (D : Digraph V) (s : Finset V) (c : V → Fin 2) (i : Fin 2)
    (x y : V) : Prop :=
  x ∈ s ∧ y ∈ s ∧ c x = i ∧ c y = i ∧ D.Adj x y

def OneSidedDeletion {V : Type} [DecidableEq V] (D : Digraph V) : Prop :=
  ∀ (s : Finset V), s.Nonempty → ∃ v ∈ s,
    {w | w ∈ s.erase v ∧ D.Adj w v}.Subsingleton ∨
    {w | w ∈ s.erase v ∧ D.Adj v w}.Subsingleton

def avoids {V : Type} (r : V → V → Prop) (v x y : V) : Prop :=
  x ≠ v ∧ y ≠ v ∧ r x y

theorem path_avoids_or_passes {V : Type} {r : V → V → Prop} {v x y : V}
    (path : TransGen r x y) :
    TransGen (avoids r v) x y ∨ ReflTransGen r x v ∧ ReflTransGen r v y := by
  classical
  by_cases hx : x = v
  · subst x
    exact Or.inr ⟨.refl,path.to_reflTransGen⟩
  induction path with
  | @single y edge =>
    by_cases hy : y = v
    · subst v
      exact Or.inr ⟨.single edge,.refl⟩
    · exact Or.inl (.single ⟨hx,hy,edge⟩)
  | @tail b c head edge ih =>
    rcases ih with away | ⟨pre,post⟩
    · by_cases hb : c = v
      · subst c
        exact Or.inr ⟨(TransGen.tail head edge).to_reflTransGen,.refl⟩
      · obtain ⟨d,_,recent⟩ := TransGen.tail'_iff.mp away
        exact Or.inl (away.tail ⟨recent.2.1,hb,edge⟩)
    · exact Or.inr ⟨pre,post.tail edge⟩

theorem loop_through_vertex_iff {V : Type} {r : V → V → Prop} {v : V} (loopless : ¬ r v v) :
    TransGen r v v ↔ ∃ x y, r v x ∧ ReflTransGen (avoids r v) x y ∧ r y v := by
  classical
  constructor
  · intro cycle
    have split {b : V} (path : TransGen r v b) :
        (∃ x y, r v x ∧ ReflTransGen (avoids r v) x y ∧ r y v) ∨
          (b ≠ v ∧ ∃ x, r v x ∧ ReflTransGen (avoids r v) x b) := by
      induction path with
      | single edge =>
        exact Or.inr ⟨fun h => loopless (h ▸ edge),_,edge,.refl⟩
      | @tail b c head edge ih =>
        rcases ih with complete | ⟨hb,x,first,interior⟩
        · exact Or.inl complete
        · by_cases hc : c = v
          · exact Or.inl ⟨x,b,first,interior,hc ▸ edge⟩
          · exact Or.inr ⟨hc,x,first,interior.tail ⟨hb,hc,edge⟩⟩
    exact (split cycle).resolve_right (fun h => h.1 rfl)
  · rintro ⟨x,y,first,interior,last⟩
    have extract (a b : V) : avoids r v a b → r a b := fun h => h.2.2
    exact (TransGen.head' first (ReflTransGen.mono extract x y interior)).tail last

theorem noCycles_iff_no_new_cycle {V : Type} {r : V → V → Prop} {v : V}
    (loopless : ¬ r v v) (acyclic : NoCycles (avoids r v)) :
    NoCycles r ↔ ¬ ∃ x y, r v x ∧ ReflTransGen (avoids r v) x y ∧ r y v := by
  constructor
  · exact fun h => mt (loop_through_vertex_iff loopless).mpr (h v)
  · intro noNew x cycle
    have never := mt (loop_through_vertex_iff loopless).mp noNew
    by_cases hx : x = v
    · exact never (hx ▸ cycle)
    · rcases path_avoids_or_passes (v := v) cycle with old | ⟨pre,post⟩
      · exact acyclic x old
      · obtain ⟨y,first,rest⟩ := post.cases_head.resolve_left (fun eq => hx eq.symm)
        exact never (TransGen.head' first (rest.trans pre))

theorem noCycles_of_noEntry {V : Type} {r s : V → V → Prop} {v : V}
    (acyclic : NoCycles s) (noEntry : ∀ x, ¬ r x v)
    (restrict : ∀ {x y}, x ≠ v → y ≠ v → r x y → s x y) : NoCycles r := by
  have acyclic' : NoCycles (avoids r v) := fun x cycle =>
    acyclic x (cycle.lift id (fun _ _ h => restrict h.1 h.2.1 h.2.2))
  exact (noCycles_iff_no_new_cycle (noEntry v) acyclic').mpr (by
    rintro ⟨_,y,_,_,last⟩
    exact noEntry y last)

theorem noCycles_of_noExit {V : Type} {r s : V → V → Prop} {v : V}
    (acyclic : NoCycles s) (noExit : ∀ y, ¬ r v y)
    (restrict : ∀ {x y}, x ≠ v → y ≠ v → r x y → s x y) : NoCycles r := by
  have acyclic' : NoCycles (avoids r v) := fun x cycle =>
    acyclic x (cycle.lift id (fun _ _ h => restrict h.1 h.2.1 h.2.2))
  exact (noCycles_iff_no_new_cycle (noExit v) acyclic').mpr (by
    rintro ⟨x,_,first,_,_⟩
    exact noExit x first)

theorem unusedColor {V : Type} {s : Set V} (small : s.Subsingleton) (c : V → Fin 2) :
    ∃ i : Fin 2, ∀ x ∈ s, c x ≠ i := by
  classical
  by_cases some : s.Nonempty
  · obtain ⟨x,hx⟩ := some
    have two (j : Fin 2) : j ≠ Fin.rev j := by fin_cases j <;> decide
    exact ⟨Fin.rev (c x),fun y hy => (small hy hx) ▸ two (c x)⟩
  · exact ⟨0,fun x hx => (some ⟨x,hx⟩).elim⟩

theorem colorOn {V : Type} [DecidableEq V] (D : Digraph V)
    (loopless : ∀ x, ¬ D.Adj x x) (deletions : OneSidedDeletion D) (s : Finset V) :
    ∃ c : V → Fin 2, ∀ i, NoCycles (coloredArc D s c i) := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨v,hv,side⟩ := deletions s hs
      obtain ⟨c,acyclic⟩ := ih (s.erase v) (Finset.erase_ssubset hv)
      obtain ⟨j,fresh⟩ : ∃ j : Fin 2,
          (∀ w ∈ s.erase v, D.Adj w v → c w ≠ j) ∨
            (∀ w ∈ s.erase v, D.Adj v w → c w ≠ j) := by
        rcases side with before | after
        · obtain ⟨j,unused⟩ := unusedColor before c
          exact ⟨j,Or.inl (fun w hw adj => unused w ⟨hw,adj⟩)⟩
        · obtain ⟨j,unused⟩ := unusedColor after c
          exact ⟨j,Or.inr (fun w hw adj => unused w ⟨hw,adj⟩)⟩
      let c' := Function.update c v j
      refine ⟨c',fun i => ?_⟩
      have kept (w : V) (hn : w ≠ v) : c' w = c w := Function.update_of_ne hn j c
      have new : c' v = j := Function.update_self v j c
      have restrict {x y : V} (hx : x ≠ v) (hy : y ≠ v) (h : coloredArc D s c' i x y) :
          coloredArc D (s.erase v) c i x y :=
        ⟨Finset.mem_erase.mpr ⟨hx,h.1⟩,Finset.mem_erase.mpr ⟨hy,h.2.1⟩,
          (kept x hx).symm.trans h.2.2.1,(kept y hy).symm.trans h.2.2.2.1,h.2.2.2.2⟩
      rcases fresh with hin | hout
      · refine noCycles_of_noEntry (acyclic i) (v := v) (fun x arc => ?_) @restrict
        by_cases hx : x = v
        · exact loopless v (hx ▸ arc.2.2.2.2)
        · exact hin x (Finset.mem_erase.mpr ⟨hx,arc.1⟩) arc.2.2.2.2
            ((kept x hx).symm.trans (arc.2.2.1.trans (arc.2.2.2.1.symm.trans new)))
      · refine noCycles_of_noExit (acyclic i) (v := v) (fun y arc => ?_) @restrict
        by_cases hy : y = v
        · exact loopless v (hy ▸ arc.2.2.2.2)
        · exact hout y (Finset.mem_erase.mpr ⟨hy,arc.2.1⟩) arc.2.2.2.2
            ((kept y hy).symm.trans (arc.2.2.2.1.trans (arc.2.2.1.symm.trans new)))
    · have empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      refine ⟨fun _ => 0,fun i x cycle => ?_⟩
      cases cycle with
      | single h => simp [coloredArc,empty] at h
      | tail _ h => simp [coloredArc,empty] at h

theorem exists_acyclic_two_color_of_one_sided_deletion {V : Type} [Fintype V]
    (D : Digraph V) (loopless : ∀ x, ¬ D.Adj x x)
    (deletions : letI := Classical.decEq V; OneSidedDeletion D) :
    ∃ c : V → Fin 2, ∀ i, AcyclicClass D {x | c x = i} := by
  classical
  obtain ⟨c,acyclic⟩ := colorOn D loopless deletions Finset.univ
  refine ⟨c,fun i x cycle => ?_⟩
  have maps (a b : {x // c x = i}) (h : D.Adj a.val b.val) :
      coloredArc D Finset.univ c i a.val b.val :=
    ⟨Finset.mem_univ _,Finset.mem_univ _,a.property,b.property,h⟩
  exact acyclic i x.val (cycle.lift (fun v => v.val) maps)

theorem exists_acyclic_two_color_of_three_degenerate {V : Type} [Fintype V] (D : Digraph V)
    (orientation : ∀ x y, D.Adj x y → ¬ D.Adj y x)
    (degreeBound : letI := Classical.decEq V
      letI := Classical.decRel D.Adj
      ∀ s : Finset V, s.Nonempty → ∃ v ∈ s,
        ((s.erase v).filter fun w => D.Adj v w ∨ D.Adj w v).card ≤ 3) :
    ∃ c : V → Fin 2, ∀ i, AcyclicClass D {x | c x = i} := by
  classical
  refine exists_acyclic_two_color_of_one_sided_deletion D
    (fun x h => orientation x x h h) ?_
  intro s hs
  obtain ⟨v,hv,small⟩ := degreeBound s hs
  refine ⟨v,hv,?_⟩
  let incoming := (s.erase v).filter fun w => D.Adj w v
  let outgoing := (s.erase v).filter fun w => D.Adj v w
  have apart : Disjoint incoming outgoing := by
    refine Finset.disjoint_left.mpr fun w hw hy => ?_
    exact orientation w v (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hy).2
  have union : incoming ∪ outgoing =
      (s.erase v).filter (fun w => D.Adj v w ∨ D.Adj w v) := by
    ext w
    simp [incoming,outgoing, and_or_left, or_comm]
  have counts : incoming.card + outgoing.card ≤ 3 := by
    rw [← Finset.card_union_of_disjoint apart,union]
    exact small
  have few : incoming.card ≤ 1 ∨ outgoing.card ≤ 1 := by omega
  rcases few with h | h
  · exact Or.inl (fun {_} ha {_} hb => Finset.card_le_one.mp h _ (Finset.mem_filter.mpr ha)
      _ (Finset.mem_filter.mpr hb))
  · exact Or.inr (fun {_} ha {_} hb => Finset.card_le_one.mp h _ (Finset.mem_filter.mpr ha)
      _ (Finset.mem_filter.mpr hb))

end AcyclicTwoColoring

#print axioms AcyclicTwoColoring.exists_acyclic_two_color_of_one_sided_deletion
#print axioms AcyclicTwoColoring.exists_acyclic_two_color_of_three_degenerate
#print axioms AcyclicTwoColoring.noCycles_iff_no_new_cycle
