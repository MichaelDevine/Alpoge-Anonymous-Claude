module
public import Proofs.WittSubspace.CurveReductionCarryWittSubspaceCarry

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction.WittSubspaceCarryNs
variable {p : ℕ} [Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

@[simp] theorem witt_subspace_eq_zero_lem_28 : (wittSubspaceDef_42 0 : WittSubspaceCarryNs p R) = 0 :=
  witt_subspace_eq_zero_lem_146 (by simp) (by simp)

theorem witt_subspace_eq_lem_502 (a b : R) : (wittSubspaceDef_42 (a + b) : WittSubspaceCarryNs p R) = wittSubspaceDef_42 a + wittSubspaceDef_42 b :=
  witt_subspace_eq_zero_lem_146 (by simp) (by rw [witt_subspace_eq_lem_2932]; simp)

theorem witt_subspace_iff_lem_86 (a : R) : (wittSubspaceDef_42 (-a) : WittSubspaceCarryNs p R) = -wittSubspaceDef_42 a := by
  rw [eq_neg_iff_add_eq_zero, ← witt_subspace_eq_lem_502, neg_add_cancel, witt_subspace_eq_zero_lem_28]

theorem witt_subspace_iff_lem_106 {a : R} : (wittSubspaceDef_42 a : WittSubspaceCarryNs p R) = 0 ↔ a = 0 :=
  ⟨fun h => by simpa using congrArg coeffDef_92 h, fun h => h ▸ witt_subspace_eq_zero_lem_28⟩

theorem witt_subspace_eq_lem_1066 (u : WittSubspaceCarryNs p R) (a : R) : coeffDef_92 (u + wittSubspaceDef_42 a) = coeffDef_92 u + a := by
  rw [witt_subspace_eq_lem_2932]; simp

theorem witt_subspace_eq_lem_1812 (u : WittSubspaceCarryNs p R) :
    coeffDef_92 (-u) = -coeffDef_92 u - sumDef_32 p (wittSubspaceDef_76 u) (-wittSubspaceDef_76 u) := by
  have h := witt_subspace_eq_lem_2932 u (-u)
  rw [add_neg_cancel, witt_coeff_eq_zero_lem_4, map_neg] at h
  linear_combination -h

theorem witt_subspace_eq_lem_2396 {u : WittSubspaceCarryNs p R} (h : wittSubspaceDef_76 u = 0) : u = wittSubspaceDef_42 (coeffDef_92 u) :=
  witt_subspace_eq_zero_lem_146 (by simp [h]) (by simp)

theorem witt_subspace_eq_lem_2870 (u : WittSubspaceCarryNs p R) : witt_teichmuller_prop_lem_4 (wittSubspaceDef_76 u) + wittSubspaceDef_42 (coeffDef_92 u) = u :=
  witt_subspace_eq_zero_lem_146 (by simp) (by rw [witt_subspace_eq_lem_1066]; simp)

@[simp] theorem witt_subspace_eq_lem_304 : (witt_teichmuller_prop_lem_4 1 : WittSubspaceCarryNs p R) = 1 :=
  witt_subspace_eq_zero_lem_146 (by simp) (by simp)

theorem witt_subspace_eq_lem_3136 (a b : R) : (witt_teichmuller_prop_lem_4 (a * b) : WittSubspaceCarryNs p R) = witt_teichmuller_prop_lem_4 a * witt_teichmuller_prop_lem_4 b :=
  witt_subspace_eq_zero_lem_146 (by simp) (by rw [witt_subspace_eq_lem_2780]; simp)

theorem abs_eq_zero_lem_458 (a : R) (n : ℕ) : (witt_teichmuller_prop_lem_4 (a ^ n) : WittSubspaceCarryNs p R) = witt_teichmuller_prop_lem_4 a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, witt_subspace_eq_lem_3136, ih, pow_succ]

theorem witt_surj_eq_lem {u : WittSubspaceCarryNs p R} (h : coeffDef_92 u = 0) : u = witt_teichmuller_prop_lem_4 (wittSubspaceDef_76 u) :=
  witt_subspace_eq_zero_lem_146 (by simp) (by simp [h])

theorem witt_surj_eq_lem_2 : Function.Surjective (trunc : WittVector p R → WittSubspaceCarryNs p R) :=
  WittVector.truncate_surjective p 2 R

section CharP
variable [CharP R p]

theorem prime_eq_zero_lem_8 (u : WittSubspaceCarryNs p R) (a : R) : u * wittSubspaceDef_42 a = wittSubspaceDef_42 (wittSubspaceDef_76 u ^ p * a) :=
  witt_subspace_eq_zero_lem_146 (by simp) (by simp [witt_subspace_eq_lem_2108, zero_pow (Fact.out : p.Prime).ne_zero])

theorem prime_eq_zero_lem_50 (a b : R) : (wittSubspaceDef_42 a * wittSubspaceDef_42 b : WittSubspaceCarryNs p R) = 0 := by
  rw [prime_eq_zero_lem_8]; simp [zero_pow (Fact.out : p.Prime).ne_zero]

private theorem witt_subspace_eq_lem_3024 (c : R) :
    (1 + wittSubspaceDef_42 c : WittSubspaceCarryNs p R) * (1 - wittSubspaceDef_42 c) = 1 := by
  calc (1 + wittSubspaceDef_42 c : WittSubspaceCarryNs p R) * (1 - wittSubspaceDef_42 c) = 1 - wittSubspaceDef_42 c * wittSubspaceDef_42 c := by ring
    _ = 1 := by rw [prime_eq_zero_lem_50, sub_zero]

theorem val_iff_lem_2 {u : WittSubspaceCarryNs p R} : IsUnit u ↔ IsUnit (wittSubspaceDef_76 u) := by
  refine ⟨fun h => h.map wittSubspaceDef_76, fun h => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, wittSubspaceDef_76 u * b = 1 := ⟨_, h.mul_val_inv⟩
  have h0 : wittSubspaceDef_76 (u * witt_teichmuller_prop_lem_4 b) = 1 := by simp [hb]
  have key : IsUnit (u * witt_teichmuller_prop_lem_4 b) := by
    rw [← witt_subspace_eq_lem_2870 (u * witt_teichmuller_prop_lem_4 b), h0, witt_subspace_eq_lem_304]
    exact IsUnit.of_mul_eq_one _ (witt_subspace_eq_lem_3024 _)
  exact isUnit_of_mul_isUnit_left key

end CharP

def IsTensorLiouvilleEqPred8 (f : R →+* S) : WittSubspaceCarryNs p R →+* WittSubspaceCarryNs p S where
  toFun u := wittDef_16 (f (wittSubspaceDef_76 u)) (f (coeffDef_92 u))
  map_one' := by exact witt_subspace_eq_zero_lem_146 (by simp) (by simp)
  map_mul' := by exact fun x y => witt_subspace_eq_zero_lem_146 (by simp) (by simp [witt_subspace_eq_lem_2780])
  map_zero' := by exact witt_subspace_eq_zero_lem_146 (by simp) (by simp)
  map_add' := by exact fun x y => witt_subspace_eq_zero_lem_146 (by simp) (by simp [witt_subspace_eq_lem_2932, prime_eq_lem_102])

@[simp] theorem witt_subspace_eq_lem_846 (f : R →+* S) (u : WittSubspaceCarryNs p R) : wittSubspaceDef_76 (IsTensorLiouvilleEqPred8 f u) = f (wittSubspaceDef_76 u) :=
  witt_prime_coeff_eq_lem _ _

@[simp] theorem witt_subspace_eq_lem_280 (f : R →+* S) (u : WittSubspaceCarryNs p R) : coeffDef_92 (IsTensorLiouvilleEqPred8 f u) = f (coeffDef_92 u) :=
  witt_coeff_eq_zero_lem_2 _ _

@[simp] theorem witt_subspace_eq_lem_1490 (f : R →+* S) (a : R) : IsTensorLiouvilleEqPred8 f (witt_teichmuller_prop_lem_4 a : WittSubspaceCarryNs p R) = witt_teichmuller_prop_lem_4 (f a) :=
  witt_subspace_eq_zero_lem_146 (by simp) (by simp)

@[simp] theorem witt_eq_lem_30 (f : R →+* S) (a : R) : IsTensorLiouvilleEqPred8 f (wittSubspaceDef_42 a : WittSubspaceCarryNs p R) = wittSubspaceDef_42 (f a) :=
  witt_subspace_eq_zero_lem_146 (by simp) (by simp)

theorem witt_eq_lem_172 (f : R →+* S) (w : WittVector p R) : IsTensorLiouvilleEqPred8 f (trunc w) = trunc (WittVector.map f w) :=
  witt_subspace_eq_zero_lem_146 (by simp) (by simp)

theorem witt_subspace_eq_lem_848 (g : S →+* T) (f : R →+* S) :
    (IsTensorLiouvilleEqPred8 g : WittSubspaceCarryNs p S →+* WittSubspaceCarryNs p T).comp (IsTensorLiouvilleEqPred8 f) = IsTensorLiouvilleEqPred8 (g.comp f) :=
  RingHom.ext fun u => witt_subspace_eq_zero_lem_146 (by simp) (by simp)

theorem witt_subspace_eq_lem_1096 (f : R →+* S) :
    (wittSubspaceDef_76 : WittSubspaceCarryNs p S →+* S).comp (IsTensorLiouvilleEqPred8 f) = f.comp wittSubspaceDef_76 :=
  RingHom.ext fun u => by simp

end Arithmetic2.CurveReduction.WittSubspaceCarryNs
