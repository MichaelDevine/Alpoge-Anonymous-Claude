import Proofs.Derivation.DerivationMvpolySubmoduleMem2
import Proofs.Derivation.DerivationKaehlerMvpoly10

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.AuxNs376.AuxNs2712

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : AuxNs400 k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

def auxDef_3043 (D : AuxNs484 Y₀ Y g d b₀) (b : Fin (Y.M + 1)) (i : Fin D.R) : derivationDef_118 k K :=
  (Y.x b ^ (D.e - 1))⁻¹ • D.ν i

def auxDef_9527 (D : AuxNs484 Y₀ Y g d b₀) (b : Fin (Y.M + 1)) (a : Fin D.P) :
    Module.Dual K (derivationDef_118 k K) :=
  (Y.x b ^ (D.kf + 1))⁻¹ • D.ω a

variable (D : AuxNs484 Y₀ Y g d b₀) (b : Fin (Y.M + 1))

theorem aux_mem_lem_1390 (i : Fin D.R) : auxDef_3043 D b i ∈ mvpolySubmoduleDef_5 Y₀ Y g d b₀ b := by
  rw [D.fld_2134 b]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem aux_mem_lem_2648 (a : Fin D.P) : auxDef_9527 D b a ∈ submoduleDef_49 Y₀ Y g d b₀ b := by
  rw [D.fld_1573 b]
  exact Submodule.subset_span ⟨a, rfl⟩

theorem aux_eq_lem_1132 (i : Fin D.R) : D.ν i = Y.x b ^ (D.e - 1) • auxDef_3043 D b i :=
  (smul_inv_smul₀ (pow_ne_zero _ (Y.x_ne b)) _).symm

theorem aux_eq_lem_13422 (a : Fin D.P) : D.ω a = Y.x b ^ (D.kf + 1) • auxDef_9527 D b a :=
  (smul_inv_smul₀ (pow_ne_zero _ (Y.x_ne b)) _).symm

theorem submodule_eq_lem_60 :
    mvpolySubmoduleDef_5 Y₀ Y g d b₀ b = Submodule.span (Y.aux_sym_7565 b) (Set.range (auxDef_3043 D b)) :=
  D.fld_2134 b

theorem submodule_eq_lem_38 :
    submoduleDef_49 Y₀ Y g d b₀ b = Submodule.span (Y.aux_sym_7565 b) (Set.range (auxDef_9527 D b)) :=
  D.fld_1573 b

variable {q : PrimeSpectrum (Y.aux_sym_7565 b)} {v : Module.Basis (Fin (n + 1)) K (derivationDef_118 k K)}

theorem aeval_sum_lem_2 (i : Fin D.R) (l : Fin (Y.M + 1)) :
    aeval Y.x (D.σ i l) / Y.x b ^ D.e =
      ∑ m, v.repr (auxDef_3043 D b i) m * (auxDef_1229 (v m) (Y.x l) / Y.x b) := by
  have hxb := Y.x_ne b
  have h2 : derivationLinearMapRingHomDef_14 (Y.x l) (auxDef_3043 D b i) =
      ∑ m, v.repr (auxDef_3043 D b i) m * auxDef_1229 (v m) (Y.x l) := by
    conv_lhs => rw [← v.sum_repr (auxDef_3043 D b i)]
    simp only [map_sum, map_smul, aux_eq_lem_14423, smul_eq_mul]
  have he : Y.x b ^ D.e = Y.x b ^ (D.e - 1) * Y.x b := by
    rw [← pow_succ, Nat.sub_add_cancel D.aux_sym_5529]
  rw [D.aeval_fld_3, ← aux_eq_lem_14423, aux_eq_lem_1132 D b i, map_smul, h2, he, smul_eq_mul,
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  field_simp

theorem aeval_sum_lem (i : Fin D.R) (a : Fin D.P) :
    aeval Y.x (D.θ i a) / Y.x b ^ (D.e + D.kf) =
      ∑ m, v.repr (auxDef_3043 D b i) m * auxDef_9527 D b a (v m) := by
  have hxb := Y.x_ne b
  have h2 : auxDef_9527 D b a (auxDef_3043 D b i) =
      ∑ m, v.repr (auxDef_3043 D b i) m * auxDef_9527 D b a (v m) := by
    conv_lhs => rw [← v.sum_repr (auxDef_3043 D b i)]
    simp only [map_sum, map_smul, smul_eq_mul]
  have he : Y.x b ^ (D.e + D.kf) = Y.x b ^ (D.kf + 1) * Y.x b ^ (D.e - 1) := by
    rw [← pow_add]
    congr 1
    have := D.aux_sym_5529
    omega
  rw [D.aeval_fld_2, aux_eq_lem_13422 D b a, aux_eq_lem_1132 D b i, LinearMap.smul_apply, map_smul, h2, he,
    smul_eq_mul, smul_eq_mul]
  field_simp

variable {z : Fin n → K} {a : Fin n → ℕ} {aux_sym_9049 : Fin n → Derivation k K K}

theorem aeval_eq_lem_10 (aux_sym_6589 : ⇑v = derivationDef_57 (aux_sym_1565 z a) aux_sym_9049 (Y.x b)) (c : Fin D.P) :
    aeval Y.x (D.u c) / Y.x b ^ (D.kf + 1) = auxDef_9527 D b c (v 0) := by
  have hxb := Y.x_ne b
  rw [D.aux_sym_2509, aux_eq_lem_13422 D b c, aux_sym_6589]
  simp only [derivationDef_57, Fin.cons_zero, LinearMap.smul_apply, smul_eq_mul]
  field_simp

theorem aux_eq_lem_12308 (aux_sym_6589 : ⇑v = derivationDef_57 (aux_sym_1565 z a) aux_sym_9049 (Y.x b)) (l : Fin (Y.M + 1)) :
    auxDef_1229 (v 0) (Y.x l) / Y.x b = Y.x l / Y.x b := by
  rw [aux_sym_6589]
  simp [derivationDef_57, auxDef_1229]

theorem aux_eq_lem_5659 (aux_sym_6589 : ⇑v = derivationDef_57 (aux_sym_1565 z a) aux_sym_9049 (Y.x b)) (m : Fin n)
    (l : Fin (Y.M + 1)) :
    auxDef_1229 (v m.succ) (Y.x l) / Y.x b = aux_sym_1565 z a m * aux_sym_9049 m (Y.x l / Y.x b) := by
  have hxb := Y.x_ne b
  rw [aux_sym_6589, Derivation.leibniz_div]
  simp only [derivationDef_57, Fin.cons_succ, auxDef_1229, Derivation.smul_apply, smul_eq_mul]
  field_simp
  ring

section Regular

variable (ht : ∀ m, ∃ t : Y.aux_sym_7565 b, t ∉ q.asIdeal ∧ (t : K) • v m ∈ mvpolySubmoduleDef_5 Y₀ Y g d b₀ b)
  (hreg : ∀ w ∈ mvpolySubmoduleDef_5 Y₀ Y g d b₀ b, ∀ m, v.repr w m ∈ Y.aux_sym_5398 b q)

include hreg in
theorem aux_mem_lem_871 (i : Fin D.R) (m : Fin (n + 1)) :
    v.repr (auxDef_3043 D b i) m ∈ Y.aux_sym_5398 b q :=
  hreg _ (aux_mem_lem_1390 D b i) m

include ht in
theorem aux_mem_lem_302 (c : Fin D.P) (m : Fin (n + 1)) :
    auxDef_9527 D b c (v m) ∈ Y.aux_sym_5398 b q := by
  obtain ⟨t, aux_sym_8012, htv⟩ := ht m
  refine ⟨t, aux_sym_8012, ?_⟩
  have := iff_of_submodule_lem_13.mp (aux_mem_lem_2648 D b c) _ htv
  simpa only [map_smul, smul_eq_mul] using this

include ht in
theorem aux_mem_lem_2671 (m : Fin (n + 1)) (l : Fin (Y.M + 1)) :
    auxDef_1229 (v m) (Y.x l) / Y.x b ∈ Y.aux_sym_5398 b q := by
  obtain ⟨t, aux_sym_8012, htv⟩ := ht m
  refine ⟨t, aux_sym_8012, ?_⟩
  have := mem_of_submodule_lem_8 htv l
  rw [← aux_eq_lem_14423, map_smul, smul_eq_mul, aux_eq_lem_14423, mul_div_assoc] at this
  exact this

include ht in
theorem sum_eq_lem_247 (m : Fin (n + 1)) : ∃ t : Y.aux_sym_7565 b, t ∉ q.asIdeal ∧
    ∃ r : Fin D.R → Y.aux_sym_7565 b, ∀ m', ∑ i, (r i : K) * v.repr (auxDef_3043 D b i) m' =
      if m = m' then (t : K) else 0 := by
  obtain ⟨t, aux_sym_8012, htv⟩ := ht m
  rw [submodule_eq_lem_60 D b] at htv
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.aux_sym_7565 b)).mp htv
  refine ⟨t, aux_sym_8012, r, fun m' => ?_⟩
  have := congrArg (fun w => v.repr w m') hr
  simp only [map_sum, Subalgebra.smul_def, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at this
  rw [this, mul_ite, mul_one, mul_zero]

include hreg in
theorem sum_eq_lem_621 : ∃ t : Y.aux_sym_7565 b, t ∉ q.asIdeal ∧ ∀ m, ∃ r : Fin D.P → Y.aux_sym_7565 b,
    ∀ m', ∑ c, (r c : K) * auxDef_9527 D b c (v m') = if m' = m then (t : K) else 0 := by
  classical
  have hP := fun i m => aux_mem_lem_871 D b hreg i m
  choose s hsq hsP using hP
  let t : Y.aux_sym_7565 b := ∏ i, ∏ m, s i m
  have aux_sym_8012 : t ∉ q.asIdeal := by
    intro h
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    obtain ⟨m, -, hm⟩ := Ideal.IsPrime.prod_mem_iff.mp hi
    exact hsq i m hm
  have htP : ∀ i m, (t : K) * v.repr (auxDef_3043 D b i) m ∈ Y.aux_sym_7565 b := by
    intro i m
    obtain ⟨c, hc⟩ : s i m ∣ t :=
      (Finset.dvd_prod_of_mem (fun m => s i m) (Finset.mem_univ m)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ m, s i m) (Finset.mem_univ i))
    rw [hc, Subalgebra.coe_mul, mul_comm (s i m : K), mul_assoc]
    exact mul_mem c.2 (hsP i m)
  refine ⟨t, aux_sym_8012, fun m => ?_⟩
  have aux_sym_4336 : (t : K) • v.coord m ∈ submoduleDef_49 Y₀ Y g d b₀ b := by
    rw [iff_of_submodule_lem_13]
    intro w hw
    rw [submodule_eq_lem_60 D b] at hw
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.aux_sym_7565 b)).mp hw
    simp only [LinearMap.smul_apply, map_sum, Subalgebra.smul_def, map_smul,
      Module.Basis.coord_apply, smul_eq_mul]
    exact sum_mem fun i _ => mul_mem (r i).2 (htP i m)
  rw [submodule_eq_lem_38 D b] at aux_sym_4336
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.aux_sym_7565 b)).mp aux_sym_4336
  refine ⟨r, fun m' => ?_⟩
  have := congrArg (fun f : Module.Dual K (derivationDef_118 k K) => f (v m')) hr
  simp only [LinearMap.sum_apply, Subalgebra.smul_def, LinearMap.smul_apply,
    smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at this
  rw [this, mul_ite, mul_one, mul_zero]

end Regular

end aux_sym_5167.AuxNs5459.AuxNs376.AuxNs2712
