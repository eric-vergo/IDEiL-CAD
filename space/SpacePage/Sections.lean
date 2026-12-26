/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Holds
import Proofs.Features
import Proofs.Marks
import Proofs.Meaning
import Proofs.Proper
import Proofs.Specs
import SpacePage.Entry

/-!
# The page "Workspace is R^3"

The headings of the page with the theorems and the open goals under each. Every name is checked by
Lean when this file is built.

## Main definitions

* `SpacePage.sections`: the page.
-/

namespace SpacePage

open LeanKernel

/-- The headings of the page, with their entries. -/
def sections : Array Section := #[
  { title := "The space in one theorem"
    theorems := #[
      ⟨``Holds.workspace, "What a recipe means in Mathlib's Euclidean space of three real \
        coordinates. The numbers of a point are its coordinates. The points that the kernel can \
        write are dense. Union, intersection and difference of recipes are those of sets of \
        points. The solid is the closure of the interior of its set: this is the definition. The \
        solid of a ball is all points at most the radius from the center. The solid of a block \
        is all points with each coordinate between those of its corners. The theorem says \
        nothing about the volume and the faces that the kernel reports."⟩] },
  { title := "The points"
    theorems := #[
      ⟨``Holds.exactPoints, "Two points that the kernel can name are the same point of space \
        exactly when the kernel's test says so."⟩,
      ⟨``Holds.densePoints, "The points that the kernel can name are dense: every ball of space, \
        however small, holds one."⟩] },
  { title := "The point set of a recipe"
    theorems := #[
      ⟨``Holds.booleans, "Union, intersection and difference of recipes are union, intersection \
        and difference of their point sets."⟩,
      ⟨``Holds.measurable, "The point set of every recipe is a Borel set, so it has a volume."⟩,
      ⟨``Holds.nullFrontier, "Its boundary has no volume and holds no ball, when the surfaces of \
        the recipe are tame, which excludes degenerate numbers."⟩,
      ⟨``Holds.tame, "A surface with well formed numbers that are those of its kind is tame. \
        This is not shown of surfaces along an ellipse and of turned conics and cubics."⟩] },
  { title := "The solid of a recipe"
    theorems := #[
      ⟨``Holds.regularClosed, "The solid is the point set without loose points, edges and faces: \
        it is the closure of its interior."⟩,
      ⟨``Holds.bounded, "A recipe that passes the kernel's test of an end is bounded, when its \
        surfaces are proper and well formed and each part is inside the box that it has. No \
        surface along an ellipse and no turned conic or cubic is proper here."⟩,
      ⟨``Holds.regularCompact, "The solid of a bounded recipe is compact."⟩,
      ⟨``Holds.regularVolume, "The solid has the same volume as the point set, when the surfaces \
        of the recipe are tame."⟩,
      ⟨``Holds.regularBooleans, "For recipes with tame surfaces, leaving out the loose parts \
        once at the end is the same as leaving them out after each operation."⟩,
      ⟨``Holds.regularPointTest, "Away from the surfaces of the recipe, the kernel's test of a \
        point says whether the point is in the solid."⟩,
      ⟨``Holds.extrude, "Extruding an outline of straight lines gives the points over the region \
        inside it."⟩,
      ⟨``Holds.revolve, "Revolving an outline of straight lines gives the points that the region \
        inside it sweeps."⟩]
    goals := #[
      ⟨``Spec.spunSurface, "The surface of a turned conic has a point where the gradient of its \
        polynomial is not zero."⟩,
      ⟨``Spec.quadricBoxed, "A quadric of revolution between two heights is inside the box that \
        the kernel gives it."⟩,
      ⟨``Spec.boxedBoxed, "A bounded part whose boundary the kernel marks exact is inside the \
        box that the kernel computes for it."⟩,
      ⟨``Spec.extrudePathSimple, "An outline of lines and arcs that the kernel extrudes does not \
        cross itself."⟩,
      ⟨``Spec.revolvePathSimple, "An outline of lines and arcs that the kernel revolves does not \
        cross itself."⟩,
      ⟨``Spec.extrudePathRegular, "Extruding an outline of lines and arcs gives the points over \
        the region inside it."⟩,
      ⟨``Spec.revolvePathRegular, "Revolving an outline of lines and arcs gives the points that \
        the region inside it sweeps."⟩] },
  { title := "Moving a solid"
    theorems := #[
      ⟨``Holds.placedRegular, "A placement that the kernel accepts is a similarity of space, and \
        volume and area change by the cube and the square of its scale."⟩] },
  { title := "Which sets of Mathlib are shown"
    theorems := #[
      ⟨``Holds.ball, "Closed balls."⟩,
      ⟨``Holds.box, "Boxes along the axes."⟩,
      ⟨``Holds.cylinder, "Solid cylinders."⟩,
      ⟨``Holds.cone, "Solid cones."⟩,
      ⟨``Holds.torus, "Solid tori."⟩,
      ⟨``Holds.hull, "Convex hulls of finitely many points."⟩,
      ⟨``Holds.combined, "Unions of such sets, and their intersections and differences without \
        loose parts."⟩] },
  { title := "Sets between two solids"
    theorems := #[
      ⟨``Holds.between, "The volume of a set between two solids is between the kernel's lower \
        bound for the inner one and its upper bound for the outer one."⟩,
      ⟨``Holds.approximable, "A set can be held between two solids whose volumes differ by as \
        little as one likes exactly when it is bounded and its boundary has no volume."⟩] },
  { title := "Volumes and areas"
    theorems := #[
      ⟨``Holds.unitBall, "The volume that the kernel reports for the unit ball is the Lebesgue \
        measure of the points with x² + y² + z² ≤ 1."⟩,
      ⟨``Holds.drilledCube, "The volume that the kernel reports for a cube with a ball taken out \
        of its middle is the Lebesgue measure of the points of the cube outside the ball."⟩,
      ⟨``Holds.unitCubeArea, "The area that the kernel reports for the unit cube is the \
        two-dimensional Hausdorff measure of its boundary. Of a reported area this is shown for \
        this one solid."⟩,
      ⟨``Holds.blocksVolume, "For a recipe made of blocks with rational corners, a second and \
        simpler computation gives the Lebesgue measure. It is not the one that the kernel \
        reports."⟩,
      ⟨``Holds.volumeChecked, "A reported volume that lies between the kernel's bounds is wrong \
        by at most the distance between the bounds."⟩,
      ⟨``Holds.blockArea, "The formula for the area of a block gives the Hausdorff measure of \
        its boundary. It is not what the kernel reports."⟩]
    goals := #[
      ⟨``Spec.volume, "Every volume that the kernel reports for a bounded recipe, and does not \
        mark approximate, is the Lebesgue measure of the solid. The recipe has well formed \
        numbers and is inside its boxes."⟩,
      ⟨``Spec.area, "Every area that the kernel reports for such a recipe, and does not mark \
        approximate, is the two-dimensional Hausdorff measure of the boundary of the solid."⟩,
      ⟨``Spec.blocksReport, "The kernel reports the right volume for every recipe made of blocks \
        with rational corners."⟩,
      ⟨``Spec.blocksExact, "For such a recipe only a note lowers the mark of the report."⟩,
      ⟨``Spec.sameMeaning, "Two such recipes of one solid get the same volume and the same area, \
        when neither report is marked approximate."⟩] },
  { title := "The boundary that the kernel builds"
    goals := #[
      ⟨``Spec.boundaryFaces, "The faces that the kernel builds make up the boundary of the \
        solid."⟩,
      ⟨``Spec.flatFaces, "For a solid with flat faces, the loops of each face bound its part of \
        the boundary."⟩,
      ⟨``Spec.edgesTold, "The boundary that the kernel builds tells the straight edges between \
        two flat faces right."⟩,
      ⟨``Spec.facesShown, "The boundary of every bounded part with flat faces has an edge on the \
        plane of each face."⟩] },
  { title := "The mark of a changed solid"
    goals := #[
      ⟨``Spec.openedMark, "Opening a solid gives a solid that is marked no more exact than the \
        boundary of the first one."⟩,
      ⟨``Spec.filledMark, "Filling a solid gives a solid that is marked no more exact than the \
        boundary of the first one."⟩] },
  { title := "Changing a solid"
    theorems := #[
      ⟨``Holds.chamferAll, "Bevelling all edges of a convex solid with flat faces keeps the \
        points inside every cut."⟩]
    goals := #[
      ⟨``Spec.grown, "Growing a solid by t gives the points within t of it."⟩,
      ⟨``Spec.hollowed, "Hollowing a solid with no face left open keeps the points near its \
        boundary."⟩,
      ⟨``Spec.wrapped, "Wrapping a solid with no face left open gives the points outside it near \
        its boundary."⟩,
      ⟨``Spec.filleted, "Rounding a straight edge between two flat faces gives what a rolling \
        ball leaves."⟩,
      ⟨``Spec.bevelled, "Bevelling such an edge cuts along the plane through the two given \
        lines."⟩,
      ⟨``Spec.drafted, "Drafting a face turns it about its line at the given level."⟩,
      ⟨``Spec.grownBlock, "A block grown by t is the points at most t from it, round at its \
        edges and corners."⟩,
      ⟨``Spec.shellBlock, "The shell of a block, with any of its faces open, is the block less \
        its hollow, which reaches the open faces."⟩,
      ⟨``Spec.hollowedBlock, "A block hollowed, with any of its faces open, is the same solid as \
        its shell."⟩,
      ⟨``Spec.wrappedBlock, "A wall around a block, with any of its faces open, is the points \
        outside the block at most t from it, up to the plane of each open face."⟩,
      ⟨``Spec.shellConvex, "A closed shell of a bounded convex solid, made of planes, balls and \
        cylinders, is its points at most t from its outside."⟩,
      ⟨``Spec.sharplyFlat, "A bounded part with flat faces, offset with sharp edges, is the \
        points behind the planes of its faces, each moved by t."⟩,
      ⟨``Spec.chamferTakes, "A chamfer of a straight convex edge that ends square takes away the \
        part of the corner that it should, and nothing else, when the result is not marked \
        approximate."⟩,
      ⟨``Spec.chamferTakesConvex, "So does a chamfer of a straight convex edge that flat faces \
        end aslant, where the solid is convex in the part that changes."⟩,
      ⟨``Spec.chamferFills, "A chamfer of a straight concave edge that ends square fills the \
        part of the corner that it should, and nothing else, when the result is not marked \
        approximate."⟩,
      ⟨``Spec.chamferRim, "A chamfer of a round rim takes away, or fills, that part of the \
        corner all round, when the result is not marked approximate."⟩,
      ⟨``Spec.roundTakes, "A round of a straight convex edge that ends square takes away what a \
        rolling ball does not reach, and nothing else, when the result is not marked \
        approximate. The solid ends at the two faces as far as the round goes."⟩,
      ⟨``Spec.roundTakesConvex, "So does a round of a straight convex edge that flat faces end \
        aslant, where the solid is convex around the part that changes."⟩,
      ⟨``Spec.roundFills, "A round of a straight concave edge that ends square fills what a \
        rolling ball does not reach, and nothing else, when the result is not marked approximate \
        and the two faces are as wide as the round."⟩,
      ⟨``Spec.roundRim, "A round of a round rim takes away, or fills, what a rolling ball does \
        not reach, all round, when the result is not marked approximate."⟩] }]

end SpacePage
