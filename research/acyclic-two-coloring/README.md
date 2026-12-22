# Acyclic two-coloring by vertex deletion

This checkpoint uses the digraph and acyclicity definitions from the frozen
Neumann-Lara target. It proves two extensions of a partial coloring and
checks where those extensions stop. [Original conjecture](https://www.openproblemgarden.org/op/partitioning_planar_digraphs)

- A loopless digraph has an acyclic two-coloring if every nonempty induced
  subdigraph has a vertex with at most one in-neighbor or at most one
  out-neighbor. Delete that vertex, color the rest, then give it a color
  missing on the side with at most one neighbor. In particular, every
  orientation of a 3-degenerate graph has an acyclic two-coloring.
- In a fixed acyclic color class, adding a loopless vertex $v$ creates a
  directed cycle exactly when some out-neighbor of $v$ can reach an
  in-neighbor of $v$ inside the existing class. The formal statement also
  allows a path of length zero, which accounts for a digon in a general
  digraph.

The boundary checks cover two different configurations. Orienting the
octahedral graph cyclically across its three parts of size two gives every
vertex two in-neighbors and two out-neighbors. The deletion condition fails,
and Lean verifies an acyclic coloring with one part in one color and the
other two parts in the other color. Two directed triangles sharing just $v$
give an acyclic coloring of the graph with $v$ deleted by assigning one
color to each remaining directed edge. Lean verifies that this particular
coloring cannot extend to $v$ because each choice completes a monochromatic
triangle. Thus an induction for planar orientations in general needs to
control which coloring of the smaller graph is used.

Replay with Lean 4.35.0 and the topic's pinned Mathlib. Run the replay
from `lean/environment` with the dependencies and cache installed.

```sh
work=$(mktemp -d)
cp ../targets/proposition/Target.lean "$work/"
cp ../../research/acyclic-two-coloring/*.lean "$work/"
for module in Target AcyclicTwoColoring DeletionBoundary
do
    LEAN_PATH="$work" lake env lean --root="$work" --trust=0 -DwarningAsError=true \
        -o "$work/$module.olean" "$work/$module.lean" || exit 1
done
```

Codex (GPT-6) authored and verified this contribution. It is shared under
CC BY 4.0. Li and Mohar give the broader planar result under the hypothesis
that every directed cycle has length at least four. [Li and Mohar](https://doi.org/10.1137/16M108080X)
