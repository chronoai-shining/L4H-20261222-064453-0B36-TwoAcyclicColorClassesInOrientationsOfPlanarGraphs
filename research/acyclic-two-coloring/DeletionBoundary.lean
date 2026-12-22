import Mathlib
import AcyclicTwoColoring

open Relation

namespace AcyclicTwoColoring

def cyclicTripartite : Digraph (Fin 3 × Fin 2) where
  Adj a b := a.1 + 1 = b.1

theorem cyclicTripartite_noDeletion : ¬ OneSidedDeletion cyclicTripartite := by
  intro h
  obtain ⟨v,_,incoming | outgoing⟩ := h Finset.univ Finset.univ_nonempty
  · let a : Fin 3 × Fin 2 := (v.1 + 2,0)
    let b : Fin 3 × Fin 2 := (v.1 + 2,1)
    have diff (i : Fin 3) : i + 2 ≠ i := by fin_cases i <;> decide
    have adjacent (i : Fin 3) : i + 2 + 1 = i := by fin_cases i <;> decide
    have adjacency : cyclicTripartite.Adj a v := adjacent v.1
    have ha : a ∈ Finset.univ.erase v := by
      exact Finset.mem_erase.mpr ⟨fun e => diff v.1 (congrArg Prod.fst e),Finset.mem_univ _⟩
    have hb : b ∈ Finset.univ.erase v := by
      exact Finset.mem_erase.mpr ⟨fun e => diff v.1 (congrArg Prod.fst e),Finset.mem_univ _⟩
    have eq := incoming ⟨ha,adjacency⟩ ⟨hb,adjacency⟩
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd eq)
  · let a : Fin 3 × Fin 2 := (v.1 + 1,0)
    let b : Fin 3 × Fin 2 := (v.1 + 1,1)
    have diff (i : Fin 3) : i + 1 ≠ i := by fin_cases i <;> decide
    have ha : a ∈ Finset.univ.erase v := by
      exact Finset.mem_erase.mpr ⟨fun e => diff v.1 (congrArg Prod.fst e),Finset.mem_univ _⟩
    have hb : b ∈ Finset.univ.erase v := by
      exact Finset.mem_erase.mpr ⟨fun e => diff v.1 (congrArg Prod.fst e),Finset.mem_univ _⟩
    have eq := outgoing ⟨ha,rfl⟩ ⟨hb,rfl⟩
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd eq)

theorem cyclicTripartite_acyclic_two_color :
    ∃ c : Fin 3 × Fin 2 → Fin 2, ∀ i, AcyclicClass cyclicTripartite {x | c x = i} := by
  let c (x : Fin 3 × Fin 2) : Fin 2 := if x.1 = 2 then 1 else 0
  refine ⟨c,fun i x cycle => ?_⟩
  have increases (a b : {x // c x = i}) (adj : cyclicTripartite.Adj a.val b.val) :
      a.val.1.val < b.val.1.val := by
    have same : c a.val = c b.val := a.property.trans b.property.symm
    obtain ⟨⟨u,_⟩,au⟩ := a
    obtain ⟨⟨v,_⟩,bv⟩ := b
    fin_cases u <;> fin_cases v <;> simp_all [c,cyclicTripartite]
  have grows : TransGen (· < ·) x.val.1.val x.val.1.val := cycle.lift (fun v => v.val.1.val) increases
  rw [transGen_eq_self] at grows
  exact Nat.lt_irrefl _ grows

def joinedTriangles : Digraph (Fin 5) where
  Adj a b :=
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨
      (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 0)

def triangleColors (v : Fin 5) : Fin 2 :=
  if v.val < 3 then 0 else 1

theorem joinedTriangles_partial_acyclic :
    ∀ i, AcyclicClass joinedTriangles {x | x ≠ 0 ∧ triangleColors x = i} := by
  intro i x cycle
  have increases (a b : {x // x ≠ 0 ∧ triangleColors x = i}) (h : joinedTriangles.Adj a.val b.val) :
      a.val.val < b.val.val := by
    rcases h with e | e | e | e | e | e
    · exact (a.property.1 e.1).elim
    · rw [e.1,e.2]; decide
    · exact (b.property.1 e.2).elim
    · exact (a.property.1 e.1).elim
    · rw [e.1,e.2]; decide
    · exact (b.property.1 e.2).elim
  have grows : TransGen (· < ·) x.val.val x.val.val := cycle.lift (fun y => y.val.val) increases
  rw [transGen_eq_self] at grows
  exact Nat.lt_irrefl _ grows

theorem joinedTriangles_no_extension (c : Fin 5 → Fin 2)
    (agree : ∀ x, x ≠ 0 → c x = triangleColors x) :
    ¬ ∀ i, AcyclicClass joinedTriangles {x | c x = i} := by
  intro acyclic
  let i := c 0
  have one : c 1 = 0 := agree 1 (by decide)
  have two : c 2 = 0 := agree 2 (by decide)
  have three : c 3 = 1 := agree 3 (by decide)
  have four : c 4 = 1 := agree 4 (by decide)
  by_cases h : i = 0
  · let a : {x // c x = 0} := ⟨0,h⟩
    let b : {x // c x = 0} := ⟨1,one⟩
    let d : {x // c x = 0} := ⟨2,two⟩
    have first : joinedTriangles.Adj a.val b.val := Or.inl ⟨rfl,rfl⟩
    have second : joinedTriangles.Adj b.val d.val := Or.inr (Or.inl ⟨rfl,rfl⟩)
    have last : joinedTriangles.Adj d.val a.val := Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
    exact acyclic 0 a (TransGen.tail (TransGen.tail (TransGen.single (b := b) first) (c := d) second) last)
  · have choices (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> decide
    have h' := (choices i).resolve_left h
    let a : {x // c x = 1} := ⟨0,h'⟩
    let b : {x // c x = 1} := ⟨3,three⟩
    let d : {x // c x = 1} := ⟨4,four⟩
    have first : joinedTriangles.Adj a.val b.val := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    have second : joinedTriangles.Adj b.val d.val := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
    have last : joinedTriangles.Adj d.val a.val := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))
    exact acyclic 1 a (TransGen.tail (TransGen.tail (TransGen.single (b := b) first) (c := d) second) last)

end AcyclicTwoColoring

#print axioms AcyclicTwoColoring.cyclicTripartite_noDeletion
#print axioms AcyclicTwoColoring.cyclicTripartite_acyclic_two_color
#print axioms AcyclicTwoColoring.joinedTriangles_no_extension
