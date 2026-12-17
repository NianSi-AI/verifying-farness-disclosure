module

public import Joint.AuditSemantic
public import Joint.AuditStress
public import Joint.Main
public import Joint.Flat
public import Joint.DialogueExact
public import Joint.MarkPath
public import Joint.Schedule
public import Joint.ReleaseUpper
public import Joint.ReleaseLower

@[expose] public section

/-!
Public entry point of the fixed-budget results and the two deterministic schedule bounds. The two-level converse
uses the explicit one-way reporting kernel with a split null prior.
-/

#check Joint.Model.Feasible
#check Joint.Budget.score
#check Joint.joint_boundary
#check Joint.absolute_constants
#check Joint.target_lower
#check Joint.three_level_lower
#check Joint.one_level_lower
#print axioms Joint.absolute_constants
#print axioms Joint.target_lower
#print axioms Joint.three_level_lower
#print axioms Joint.one_level_lower
#check Joint.Budget.twoScore
#check Joint.two_level_lower
#check Joint.two_level_bilateral_lower
#print axioms Joint.one_level_bilateral_lower
#print axioms Joint.two_level_bilateral_lower
#print axioms Joint.three_level_bilateral_lower

#check Joint.Budget.profileScore
#check Joint.universal_profile_test
#check Joint.profile_boundary
#print axioms Joint.universal_profile_test
#print axioms Joint.profile_boundary

#check Joint.Game.reduce
#check Joint.Dialogue.Works
#check Joint.Dialogue.iff_unrestricted
#check Joint.Dialogue.unrestricted_boundary
#check Joint.Dialogue.level_boundary
#check Joint.Dialogue.realize
#print axioms Joint.Dialogue.iff_unrestricted
#print axioms Joint.Dialogue.unrestricted_boundary
#print axioms Joint.Dialogue.level_boundary
#print axioms Joint.Dialogue.realize

#check Joint.Stage.Marks.Active.estimates
#print axioms Joint.Stage.Marks.Active.transition
#print axioms Joint.Stage.Marks.Active.history
#print axioms Joint.Stage.Marks.Active.trusted_update
#print axioms Joint.Stage.Marks.Active.estimates

#check Joint.Stage.Marks.survival_formula
#print axioms Joint.Stage.Marks.survival_formula
#check Joint.Stage.pilot_regret
#check Joint.Stage.panel_sound
#check Joint.Stage.cost_menu
#print axioms Joint.Stage.pilot_regret
#print axioms Joint.Stage.panel_sound
#print axioms Joint.Stage.cost_menu

#check Joint.Stage.Causal
#check Joint.Stage.AboveCutoff
#check Joint.Stage.deterministic_upper
#check Joint.Stage.unrestricted_power
#print axioms Joint.Stage.deterministic_upper
#print axioms Joint.Stage.unrestricted_power
#print axioms Joint.Stage.mixed_sound

#check Joint.Stage.releaseIndex
#check Joint.Stage.Draw.Works
#check Joint.Stage.deterministic_boundary
#print axioms Joint.Stage.deterministic_boundary
