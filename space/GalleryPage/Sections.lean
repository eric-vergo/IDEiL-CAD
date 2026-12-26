/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Gallery.Archimedes
import Gallery.Balls
import Gallery.ChainLinks
import Gallery.CornerCut
import Gallery.CrossedRods
import Gallery.General
import Gallery.Hollow
import Gallery.NapkinRings
import Gallery.ORing
import Gallery.OwnCut
import Gallery.Pegs
import Gallery.Revolved
import Gallery.Rings
import Gallery.Shaft
import Gallery.SketchedRing
import Gallery.TurningBar
import Gallery.TurningCube
import GalleryPage.Entry

/-!
# The page "Parts and Their Theorems"

The headings of the page with the parts, the pictures and the theorems under each. Every name is
checked by Lean when this file is built.

## Main definitions

* `GalleryPage.sections`: the page.
-/

namespace GalleryPage

open Gallery

/-- The headings of the page, with their entries. -/
def sections : Array Section := #[
  { title := "A Revolved Circle Is a Torus"
    text := #["This theorem is about each circle beside the axis. The two groups that follow show \
        parts with numbers: open `Gallery/SketchedRing.lean` or `Gallery/ORing.lean` of the \
        folder `space/` in the app.",
      "*A number of the kernel* is a number that the kernel can write: a rational number, or an \
        expression with square roots."]
    definitions := #[``Shapes.disc, ``Shapes.axial, ``Shapes.revolved, ``LeanKernel.Spec.radius]
    theorems := #[
      { name := ``General.revolvedCircle
        words := "Draw a full circle as one arc back to its start. If the kernel accepts it as an \
          outline to revolve, the solid is the revolved disc. It is a solid torus exactly when the \
          radius is less than the distance of the center from the axis. The same is true for the \
          surface and the torus."
        beyond := "The circle must be drawn with numbers of the kernel. The axis is the z \
          axis." }] },
  { title := "An O-Ring from a Sketch"
    text := #["Draw a circle, and a line in the same plane that is outside the circle. Revolve the \
      circle about the line. The result is an O-ring, and its surface is a torus."]
    shots := #[
      { name := "gallery-sketched"
        alt := "A sketch of a circle and a line, and the O-ring in the CAD view"
        caption := "The circle has radius 1. Its center is 3 from the line."
        parts := #[``SketchedRing.plan, ``SketchedRing.oring] }]
    parts := #[``SketchedRing.plan, ``SketchedRing.oring]
    theorems := #[
      { name := ``SketchedRing.oring_torus
        words := "The kernel accepts the O-ring that the sketch gives. It is a solid torus, and \
          its surface is a torus."
        beyond := "It says nothing about the size or about the roundness. It does not say that the \
          sketch looks like the drawing that you want. If you change the sketch, Lean checks the \
          theorem again. If the circle reaches the line, the proof fails." }] },
  { title := "An O-Ring from Numbers"
    text := #["This O-ring has the same sizes. The circle is written as numbers, without a sketch. \
      leancad's proofs also give its volume."]
    shots := #[
      { name := "gallery-oring"
        alt := "A file with an O-ring, and the O-ring in the CAD view"
        caption := "The circle has radius 1. Its center is 3 from the axis."
        parts := #[``ORing.oring] }]
    parts := #[``ORing.oring]
    theorems := #[
      { name := ``ORing.oring_torus
        words := "The kernel accepts the O-ring. It is a solid torus, and its surface is a torus."
        beyond := "It says nothing about the size or about the roundness." },
      { name := ``ORing.oring_volume
        words := "The kernel accepts the O-ring, and its volume is 6·π²."
        beyond := "It says nothing about the number that `#cad` shows. In the folder `space/`, \
          the app marks that number *approximate*." }] },
  { title := "Other Rings"
    text := #["The last theorem of this group compares the O-ring with the crate of the \
      next group."]
    shots := #[
      { name := "gallery-tilted"
        alt := "An O-ring about a slanting axis in the CAD view"
        caption := "The O-ring about a slanting axis."
        parts := #[``Rings.oring, ``Rings.tilted] },
      { name := "gallery-washer"
        alt := "A washer in the CAD view"
        caption := "A washer."
        parts := #[``Rings.washer] }]
    parts := #[``Rings.oring, ``Rings.tilted, ``Rings.drawn, ``Rings.washer, ``Rings.horn,
      ``Rings.crate]
    theorems := #[
      { name := ``Rings.tilted_torus
        words := "The kernel accepts the O-ring about the slanting axis. It is a solid torus, and \
          its surface is a torus." },
      { name := ``Rings.drawn_torus
        words := "The circle of this ring is drawn as two half circles. The kernel accepts the \
          ring. It is a solid torus, and its surface is a torus." },
      { name := ``Rings.washer_torus
        words := "The kernel accepts the washer. It is a solid torus, and its surface is a torus."
        beyond := "The washer has edges and flat faces. A homeomorphism does not keep edges, so \
          the theorem does not mention them." },
      { name := ``Rings.horn_not_torus
        words := "The kernel accepts the revolved circle that touches its axis. The solid is not a \
          solid torus, and its surface is not a torus."
        beyond := "It does not say what the solid is." },
      { name := ``Rings.oring_not_crate
        words := "The kernel accepts the O-ring and the crate. The two solids are not \
          homeomorphic. Their surfaces are not homeomorphic." }] },
  { title := "Parts Without a Hole"
    text := #["These six parts look different. Each is a ball up to homeomorphism."]
    shots := #[
      { name := "gallery-lens"
        alt := "A lens in the CAD view"
        caption := "The lens: the common part of two balls."
        parts := #[``Balls.lens] },
      { name := "gallery-corner"
        alt := "A tetrahedron in the CAD view"
        caption := "The corner piece."
        parts := #[``Balls.corner] }]
    parts := #[``Balls.crate, ``Balls.pin, ``Balls.point, ``Balls.lens, ``Balls.wedge,
      ``Balls.corner]
    theorems := #[
      { name := ``Balls.crate_ball
        words := "The kernel accepts the crate. It is a ball, and its surface is a sphere."
        beyond := "It says nothing about the size or about the roundness. This is also true for \
          the five theorems that follow." },
      { name := ``Balls.pin_ball
        words := "The kernel accepts the pin, a cylinder along a slanting axis. It is a ball, and \
          its surface is a sphere." },
      { name := ``Balls.point_ball
        words := "The kernel accepts the cone. It is a ball, and its surface is a sphere." },
      { name := ``Balls.lens_ball
        words := "The kernel accepts the lens. It is a ball, and its surface is a sphere." },
      { name := ``Balls.wedge_ball
        words := "The kernel accepts the wedge. It is a ball, and its surface is a sphere." },
      { name := ``Balls.corner_ball
        words := "The kernel accepts the corner piece. It is a ball, and its surface is a \
          sphere." }] },
  { title := "Parts with a Closed Cavity"
    text := #["From the outside you cannot see the cavity. The surface has a second piece there."]
    shots := #[
      { name := "gallery-casket"
        alt := "A box with a cavity, cut in half, in the CAD view"
        caption := "The box, cut in half for the picture. This is the part `halved`. The theorem \
          is about the closed box `casket`."
        parts := #[``Hollow.casket, ``Hollow.halved] }]
    parts := #[``Hollow.shell, ``Hollow.float, ``Hollow.casket]
    theorems := #[
      { name := ``Hollow.float_spheres
        words := "The kernel accepts the hollow ball. Its surface is two separate spheres, and it \
          is not connected."
        beyond := "It does not say which of the two is inside. This is also true for the theorem \
          that follows." },
      { name := ``Hollow.casket_spheres
        words := "The kernel accepts the box with the cavity. Its surface is two separate spheres, \
          and it is not connected." }] },
  { title := "A Bar That Turns in a Window"
    text := #["The bar is in the middle of a square window and turns about its own axis. The \
        theorems are about all angles.",
      "The solids are closed. Thus *touch* has its exact meaning: a point that is in the two \
        solids."]
    shots := #[
      { name := "gallery-bar-wide"
        alt := "A bar in the middle of a wide square window, in the CAD view"
        caption := "The bar in the window that is 12 wide. This picture shows the union \
          `barInWide`. The theorem is about `bar` and `wide`."
        parts := #[``TurningBar.bar, ``TurningBar.wide, ``TurningBar.barInWide] },
      { name := "gallery-bar-narrow"
        alt := "A bar in the middle of a narrow square window, in the CAD view"
        caption := "The bar in the window that is 9 wide, as drawn. This picture shows the union \
          `barInNarrow`."
        parts := #[``TurningBar.bar, ``TurningBar.narrow, ``TurningBar.barInNarrow] }]
    parts := #[``TurningBar.bar, ``TurningBar.wide, ``TurningBar.narrow]
    definitions := #[``LeanKernel.Assembly.turn]
    theorems := #[
      { name := ``TurningBar.bar_turns
        words := "The kernel accepts the bar and the plate with the wide window. The bar turns \
          about its own axis in the window and touches the plate at no angle."
        beyond := "It does not say how large the gap is." },
      { name := ``TurningBar.bar_sticks
        words := "The kernel accepts the bar and the plate with the narrow window. As drawn, the \
          bar does not touch the plate. At some angle it does."
        beyond := "It does not say at which angle." }] },
  { title := "Pegs and Holes"
    text := #["There are three different questions about a peg and a hole:",
      "* `StandsThrough`: can the peg stand lengthwise through the hole? One end is on each side \
        of the plate, and the peg and the plate do not overlap.",
      "* `SlidesThrough`: is there a position from which the peg slides straight through? The peg \
        moves along the axis of the hole, from one side of the plate to the other side. On the way \
        it does not overlap the plate, and it does not turn, tilt or move to the side.",
      "* `MovesThrough`: is there a motion that takes the peg through? The peg can turn, tilt and \
        move to the side on the way. At the start, all of the peg is on or above the upper side \
        of the plate. At the end, all of it is on or below the lower side. At no time does it \
        overlap the plate, and it does not go round the edge of the plate.",
      "Two solids *overlap* if they have a common inner point. They can touch."]
    shots := #[
      { name := "gallery-bored"
        alt := "A plate with a round hole in the CAD view"
        caption := "The plate with the round hole of diameter 10."
        parts := #[``Pegs.bored] },
      { name := "gallery-peg"
        alt := "A square peg in the CAD view"
        caption := "The square peg of side 7."
        parts := #[``Pegs.peg] }]
    parts := #[``Pegs.bored, ``Pegs.drill, ``Pegs.peg, ``Pegs.bigPeg, ``Pegs.shortPeg,
      ``Pegs.window, ``Pegs.punch, ``Pegs.rod, ``Pegs.bigRod]
    definitions := #[``LeanKernel.Assembly.StandsThrough, ``LeanKernel.Assembly.SlidesThrough,
      ``LeanKernel.Assembly.MovesThrough]
    theorems := #[
      { name := ``Pegs.peg_fits
        words := "The kernel accepts the square peg of side 7 and length 20, and the plate with \
          the round hole of diameter 10. The peg can stand lengthwise through the hole. There is a \
          position from which it slides straight through." },
      { name := ``Pegs.peg_no_motion
        words := "The kernel accepts the square peg of side 7.1 and length 20, and the same plate. \
          No motion takes this peg through the hole, however it turns, tilts and moves sideways on \
          the way."
        beyond := "The peg is rigid: it does not bend." },
      { name := ``Pegs.short_peg_passes
        words := "The kernel accepts the square peg of side 7.1 and length 6, and the same plate. \
          In no position does the peg stand lengthwise through the hole. But there is a position \
          from which it slides straight through."
        beyond := "It does not say what the position is." },
      { name := ``Pegs.rod_fits
        words := "The kernel accepts the round peg of diameter 12 and length 20, and the plate \
          with the square hole that is 12 wide. The peg can stand lengthwise through the hole. \
          There is a position from which it slides straight through."
        beyond := "The theorem excludes an overlap and not a contact. The peg is as wide as the \
          hole, so it touches the plate." },
      { name := ``Pegs.rod_no_motion
        words := "The kernel accepts the round peg of diameter 12.02 and length 20, and the same \
          plate with the square hole. No motion takes this peg through the hole, however it turns, \
          tilts and moves sideways on the way."
        beyond := "The peg is rigid: it does not bend." }] },
  { title := "Two Links of a Chain"
    text := #["*There is a plane between two sets* if one set is on each side of the plane. Each \
      set can touch the plane. Two links that are far apart have a plane between \
      them."]
    shots := #[
      { name := "gallery-chain"
        alt := "Two linked rings in the CAD view"
        caption := "The two links, as the two bodies of `chain`. The app marks the drawing of each \
          body *approximate*. The theorem is about `link` and `nextLink`."
        parts := #[``ChainLinks.link, ``ChainLinks.nextLink, ``ChainLinks.chain] }]
    parts := #[``ChainLinks.link, ``ChainLinks.nextLink]
    definitions := #[``LeanKernel.Assembly.Separated]
    theorems := #[
      { name := ``ChainLinks.links_hold
        words := "The kernel accepts the two links, and they do not overlap. Keep the first link \
          in its place. Move the second link as a rigid body, continuously and without overlap. \
          Then at no time is there a plane between the two links."
        beyond := "It is about rigid links. It does not say what happens if a link bends or \
          breaks." }] },
  { title := "A Shaft in a Hole, for All Sizes in the Tolerances"
    text := #["The shaft and the hole have the nominal diameter 10. The shaft can have each \
        diameter from 9.986 to 9.995, and the hole each diameter from 10 to 10.015. The shaft is \
        30 long. The plate is 40 by 40, and 12 thick.",
      "The first two theorems are about sets of points and not about a recipe. The diameters are \
        all real numbers in the tolerances. The third theorem is about solids of the kernel."]
    shots := #[
      { name := "gallery-shaft"
        alt := "A shaft in the hole of a plate, in the CAD view"
        caption := "One shaft in one hole: diameter 9.99 in diameter 10.01. The gap is too small \
          to see."
        parts := #[``Shaft.plateOf, ``Shaft.shaftOf, ``Shaft.runningShaft] }]
    parts := #[``Shaft.shaftOf, ``Shaft.plateOf]
    definitions := #[``LeanKernel.Assembly.shaft, ``LeanKernel.Assembly.holed]
    theorems := #[
      { name := ``Shaft.shaft_runs
        words := "For each shaft and each hole in the tolerances, and for each depth of the shaft: \
          the shaft and the plate do not overlap, and each point of the shaft is at least 0.0025 \
          from each point of the plate."
        beyond := "The shaft and the hole are round and straight and have the same axis. The \
          theorem does not cover errors of form or of position." },
      { name := ``Shaft.shaft_not_more
        words := "It is not true that all shafts and all holes in these tolerances keep a gap of \
          0.003."
        beyond := "It does not say which sizes have a smaller gap." },
      { name := ``Shaft.solids_run
        words := "The first theorem for solids of the kernel, for all sizes in the tolerances and \
          all depths that the kernel can write."
        beyond := "The shaft and the hole are round and straight and have the same axis, as \
          above. The theorem does not say that the kernel accepts the solids." }] },
  { title := "Two Napkin Rings"
    text := #["Drill a hole through the center of a ball. Here are two balls of different size, \
      with holes of different size."]
    shots := #[
      { name := "gallery-napkin-large"
        alt := "A ball of radius 5 with a drilled hole, in the CAD view"
        caption := "The ball of radius 5, with a hole of radius 3."
        parts := #[``NapkinRings.large] },
      { name := "gallery-napkin-small"
        alt := "A ball of radius 13/3 with a drilled hole, in the CAD view"
        caption := "The ball of radius 13/3, with a hole of radius 5/3. The two pictures do not \
          have the same scale."
        parts := #[``NapkinRings.small] }]
    parts := #[``NapkinRings.large, ``NapkinRings.small]
    definitions := #[``LeanKernel.heightAlong]
    theorems := #[
      { name := ``NapkinRings.large_volume
        words := "The kernel accepts the drilled ball of radius 5. Along the hole it is 8 high, \
          and its volume is 256/3·π." },
      { name := ``NapkinRings.small_volume
        words := "The kernel accepts the drilled ball of radius 13/3. Along the hole it is 8 high, \
          and its volume is 256/3·π." }] },
  { title := "A Cone, a Ball and a Cylinder"
    text := #["The three parts have the radius 3 and the height 6. Their volumes are as 1 to 2 to \
      3."]
    shots := #[
      { name := "gallery-cone"
        alt := "A cone in the CAD view"
        caption := "The cone."
        parts := #[``Archimedes.cone] }]
    parts := #[``Archimedes.cone, ``Archimedes.sphere, ``Archimedes.can]
    theorems := #[
      { name := ``Archimedes.cone_volume
        words := "The kernel accepts the cone, and its volume is 18·π." },
      { name := ``Archimedes.sphere_volume
        words := "The kernel accepts the ball, and its volume is 36·π." },
      { name := ``Archimedes.can_volume
        words := "The kernel accepts the cylinder, and its volume is 54·π." }] },
  { title := "The Common Part of Two Crossed Rods"
    text := #["Two round rods of radius 3 and length 10 cross at a right angle in their middles."]
    shots := #[
      { name := "gallery-crossed"
        alt := "The common part of two crossed rods, in the CAD view"
        caption := "The common part of the two rods."
        parts := #[``CrossedRods.shared] }]
    parts := #[``CrossedRods.shared]
    theorems := #[
      { name := ``CrossedRods.shared_volume
        words := "The kernel accepts the common part of the two rods, and its volume is 144." }] },
  { title := "Revolved Outlines"
    text := #["An outline is drawn beside an axis and revolved about it. Pappus's centroid \
      theorem gives the volume: the enclosed area times the length of the path of its centroid."]
    shots := #[
      { name := "gallery-bushing"
        alt := "A washer with a round inner side, in the CAD view"
        caption := "The rectangle with a round side, revolved."
        parts := #[``Revolved.bushing] }]
    parts := #[``Revolved.halfDisc, ``Revolved.bushing]
    definitions := #[``LeanKernel.Spec.region, ``LeanKernel.Spec.pieces,
      ``LeanKernel.Spec.legPoints, ``LeanKernel.Spec.rot, ``LeanKernel.Spec.pt2,
      ``LeanKernel.centroid]
    theorems := #[
      { name := ``Revolved.halfDisc_volume
        words := "The kernel accepts the outline of half a disc of radius 2 with its straight side \
          on the axis. The volume is 32/3·π. It is the enclosed area times the length of the path \
          of the centroid."
        beyond := "It gives no number for the area and no number for the centroid." },
      { name := ``Revolved.bushing_volume
        words := "The kernel accepts the outline of the rectangle with a round side. The volume is \
          92/3·π + 3·π². It is the enclosed area times the length of the path of the centroid."
        beyond := "It gives no number for the area and no number for the centroid." }] },
  { title := "A Cube Cut into 27 Bodies"
    text := #["One profile, revolved about each axis on the two sides, cuts a cube of side 54 six \
        times. The part is in leancad's file `Examples/Features/TurningCube.lean`, with these \
        numbers. The file `Gallery/TurningCube.lean` does not prove the theorem again. It cites \
        the theorem of leancad's proofs, for which Lean needs about 14 GB of memory."]
    shots := #[
      { name := "gallery-cube"
        alt := "A cube cut into 27 bodies, in the CAD view"
        caption := "The 27 bodies. The app marks the drawing of each body *approximate*."
        parts := #[``Examples.Features.TurningCube.side, ``Examples.Features.TurningCube.inner,
          ``Examples.Features.TurningCube.profile, ``Examples.Features.TurningCube.cube,
          ``Examples.Features.TurningCube.right, ``Examples.Features.TurningCube.left,
          ``Examples.Features.TurningCube.back, ``Examples.Features.TurningCube.front,
          ``Examples.Features.TurningCube.top, ``Examples.Features.TurningCube.bottom] }]
    parts := #[``Examples.Features.TurningCube.side, ``Examples.Features.TurningCube.inner,
      ``Examples.Features.TurningCube.profile, ``Examples.Features.TurningCube.cube,
      ``Examples.Features.TurningCube.right, ``Examples.Features.TurningCube.left,
      ``Examples.Features.TurningCube.back, ``Examples.Features.TurningCube.front,
      ``Examples.Features.TurningCube.top, ``Examples.Features.TurningCube.bottom]
    theorems := #[
      { name := ``TurningCube.bottom_bodies
        words := "The kernel accepts the part, and it has 27 bodies. The kernel accepts the recipe \
          of each. Each has an inner point, and a volume that is not zero and not infinite. \
          Together they are exactly the cube of side 54. No two have a common inner point. \
          The sum of their volumes is 54³ = 157464."
        beyond := "It does not say that the layers turn, or \
          that each body is in one piece. The names of the bodies are not in it. A cube that you \
          make with other numbers or with a sketch is a different part." }] },
  { title := "Cuts of Your Own"
    text := #["A block is cut by a plane, and then by a cone. The proof is one \
        line, `by split_chain`. The same line can prove other sequences \
        of cuts, when each cut is a part of its own."]
    shots := #[
      { name := "gallery-owncut"
        alt := "A block cut into bodies by a plane and a cone, in the CAD view"
        caption := "The bodies of `core`. The app marks the drawing of each body *approximate*."
        parts := #[``OwnCut.stock, ``OwnCut.lid, ``OwnCut.core] }]
    parts := #[``OwnCut.stock, ``OwnCut.lid, ``OwnCut.core]
    definitions := #[``LeanKernel.Res.Divides, ``LeanKernel.Bodies.Divide,
      ``LeanKernel.Bodies.From, ``LeanKernel.Cutter.Tame, ``LeanKernel.Solid.Tame,
      ``LeanKernel.Surf.Tame]
    theorems := #[
      { name := ``OwnCut.core_divides
        words := "If the kernel gives the bodies of the part, it also gives the block, and the \
          bodies are together exactly the solid of the block. No two have a common inner point. \
          The sum of their volumes is the volume of the block."
        beyond := "It does not say that the kernel accepts the part, how many bodies there are, or \
          that a body is not empty." },
      { name := ``General.splitChain
        words := "Start with one solid and split it as often as you like, by planes, or by \
          profiles of lines and circular arcs that are revolved or extruded. The bodies are \
          together exactly the solid of the start. No two have a common inner point. The sum of \
          their volumes is the volume of the solid."
        beyond := "It does not say that the kernel accepts a split. There is no other operation \
          between the splits. Some of the bodies can be empty. The statement asks for cutters that \
          meet a condition, `Cutter.Tame`. That planes and these profiles meet it is proved by \
          other theorems of leancad." }] },
  { title := "A Part as a Set of Points"
    text := #["{ref \"workspace-pictures\"}[Three Solids] has a picture of this part: a cube \
      without the part of a ball about one of its corners."]
    parts := #[``CornerCut.cornerCut]
    theorems := #[
      { name := ``CornerCut.cornerCut_set
        words := "The kernel accepts the part. Take all points of space with each coordinate from \
          0 to 2, without the points at most 1 from the corner `(2, 0, 2)`. The solid is the \
          closure of the interior of this set."
        beyond := "It says nothing about the volume and the faces that `#cad` shows." }] },
  { title := "The General Theorems About Shapes"
    text := #["The theorems of this group and of the two groups that follow are about all parts of \
        a kind. A part of your own can use them.",
      "`isTorus`, `isConvex` and `convexMissesAxis` are tests. Lean's proof checker runs such a \
        test on the recipe, with `by decide +kernel`. If a test fails, the theorem says nothing \
        about the part."]
    definitions := #[``LeanKernel.Solid.isTorus, ``LeanKernel.Solid.isConvex,
      ``LeanKernel.Solid.convexMissesAxis, ``LeanKernel.solidTorus]
    theorems := #[
      { name := ``General.torus
        words := "If a part passes the test `isTorus`, the kernel accepts it, it is a solid torus, \
          and its surface is a torus."
        beyond := "The test reads recipes with one torus surface." },
      { name := ``General.roundTorus
        words := "If a part passes the test `isTorus`, the kernel accepts it, and its solid is a \
          round solid torus: the points at most `r` from a circle of radius `R`, with `r < R`." },
      { name := ``General.ball
        words := "If a part passes the test `isConvex`, the kernel accepts it, it is a ball, and \
          its surface is a sphere."
        beyond := "The test reads intersections of half-spaces, balls, cylinders and cones. A \
          convex part that is a union or a cut does not pass, and a thin part in a slanting \
          position can fail." },
      { name := ``General.convexOutline
        words := "If an outline of straight lines passes the test `convexMissesAxis`, the kernel \
          accepts the revolved outline. It is a solid torus, and its surface is a torus."
        beyond := "The outline must be one convex polygon, with all corners off the axis. An \
          outline with arcs is not covered." },
      { name := ``General.ringIsNoBall
        words := "The kernel accepts a part that passes `isTorus` and a part that passes \
          `isConvex`. The two solids are not homeomorphic, and their surfaces are not \
          homeomorphic." }] },
  { title := "The General Theorems About Fit and Motion"
    text := #["The last theorem of this group is about real sizes. In the other theorems, all \
        sizes are numbers of the kernel, and lengths and radii are larger than zero. The words \
        that the groups above define are not defined again here."]
    definitions := #[``LeanKernel.Assembly.boredPlate, ``LeanKernel.Assembly.windowPlate,
      ``LeanKernel.Assembly.Hooked]
    theorems := #[
      { name := ``General.barInWindow
        words := "A bar is in the middle of a square window. As drawn, it does not touch the plate \
          exactly when its two sides are less than the width of the window. It touches the plate \
          at no angle exactly when its diagonal is less than this width."
        beyond := "The bar turns about its own axis. The bar and the plate must have at least one \
          height in common." },
      { name := ``General.squarePegStraight
        words := "A square peg has side `a` and length `L`. A flat plate has a round hole of \
          radius `r`. There is a position from which the peg slides straight through exactly when \
          a² ≤ 2r² or a² + L² ≤ (2r)²."
        beyond := "The peg does not change its position on the way. For a peg that tilts or turns \
          on the way, see the two theorems about motions." },
      { name := ``General.roundPegStraight
        words := "A round peg has radius `r` and length `L`. A flat plate has a square hole of \
          width 2b. There is a position from which the peg slides straight through exactly when r \
          ≤ b or 2r + L ≤ 2√2·b."
        beyond := "The peg does not change its position on the way. For a peg that tilts or turns \
          on the way, see the two theorems that follow." },
      { name := ``General.squarePegMotion
        words := "A square peg has side `a` and length `L`. A flat plate has a round hole of \
          radius `r`. Let the peg be at least as long as it is wide. Then some motion takes it \
          through the hole exactly when a² ≤ 2r²: the diagonal of its end is at most the diameter \
          of the hole. For a peg of each length, some motion takes it through if a² ≤ 2r² or \
          a² + L² ≤ (2r)²."
        beyond := "The peg does not bend. For a peg that is shorter than it is wide, the theorem \
          gives only cases in which it goes through." },
      { name := ``General.roundPegMotion
        words := "A round peg has radius `r` and length `L`. A flat plate has a square hole of \
          width 2b. Let the peg be at least as long as it is wide. Then some motion takes it \
          through the hole exactly when r ≤ b: its diameter is at most the width of the hole. For \
          a peg of each length, some motion takes it through if r ≤ b or 2r + L ≤ 2√2·b."
        beyond := "The peg does not bend. For a peg that is shorter than it is wide, the theorem \
          gives only cases in which it goes through." },
      { name := ``General.chainLink
        words := "Two equal round rings go each through the hole of the other. They do not \
          overlap. Keep the first in its place and move the second as a rigid body, continuously \
          and without overlap. Then at no time is there a plane between them."
        beyond := "The radius of the tube is at most half the radius of the ring. At the start, \
          the second ring is at a right angle to the first, with its center on the center circle \
          of the first." },
      { name := ``General.hookedRings
        words := "Two round rings of all sizes are linked in some position. Keep the first in its \
          place. The second can move, bend, stretch and shrink continuously. If it never touches \
          the first, then at no time is there a plane between them."
        beyond := "*Linked* means: the center circle of the second ring crosses the plane of the \
          center circle of the first ring at one point inside that circle and at one point outside \
          it. The first ring keeps its shape. A motion with contact is not covered." },
      { name := ``General.fitWithinTolerance
        words := "All shafts and all holes in their tolerances go together with a gap of at least \
          `g` exactly when the diameter of the largest shaft is less than that of the smallest \
          hole by 2`g` or more."
        beyond := "This is about sets of points with all real sizes. The shaft and the hole are \
          round and straight and have the same axis." }] },
  { title := "The General Theorems About Volume"
    text := #["In these theorems, each size is a number of the kernel."]
    definitions := #[``LeanKernel.Spec.legFit, ``LeanKernel.Spec.IsArc, ``LeanKernel.Solid.axial]
    theorems := #[
      { name := ``General.napkinRing
        words := "Drill a hole of radius `r` through the center of a ball of radius `R`, with \
          0 < r < R. The rest is 2√(R² − r²) high. Its volume is π/6 times the cube of this \
          height."
        beyond := "The hole must go fully through the ball." },
      { name := ``General.archimedes
        words := "A cylinder is as high as it is wide. The ball about its center touches its two \
          ends and its side. The base of the cone is one end of the cylinder, and its apex \
          is the center of the other end. The cylinder contains the cone and the ball, and the \
          volumes of the cone, the ball and the cylinder are as 1 to 2 to 3." },
      { name := ``General.crossedCylinders
        words := "Two round rods of the same radius `r` cross at a right angle. The volume of \
          their common part is 16/3·r³."
        beyond := "The axes of the rods must meet, and each rod must go on for at least `r` on \
          each side of the crossing." },
      { name := ``General.pappus
        words := "Revolve an outline of straight lines and circular arcs that the kernel accepts. \
          The volume is the enclosed area times the length of the path of its centroid."
        beyond := "An outline with an arc of a different conic is not covered. The numbers of the \
          outline must be numbers of the kernel." },
      { name := ``General.revolvedCircleVolume
        words := "Revolve a full circle of radius `r` with its center at the distance `R` from the \
          axis, drawn as one arc back to its start. If the kernel accepts it, the volume is \
          πr² · 2πR."
        beyond := "The circle must be drawn with numbers of the kernel." }] }]

end GalleryPage
