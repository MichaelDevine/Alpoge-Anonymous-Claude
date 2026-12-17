import Proofs.Matrix.MatrixSubmoduleLinearMapLt

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.A
open Matrix Filter Topology IsUltrametricDist aux_sym_6671.L aux_sym_6671.E.AuxNs4262 Module
open NormedSpace (exp)
open E (aux_sym_274 aux_sym_3254 aux_sym_7106)
open aux_sym_2639 (aux_sym_6650 submodulePrimeCoprimeDef)
open E.PadicMatrixNs (aux_decl_187)
variable {l : ℕ} [Fact l.Prime] {D : AuxStruct54} {π π' : aux_sym_5046 D.n ℚ}

theorem norm_lt_of_linear_map_coprime_lem (r : AuxNs297 D.L π π') (mk : aux_sym_2206 D.n) {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X)
    (ny : ad D.L ℝ y * aux_decl_38 ℝ π = aux_decl_38 ℝ π * ad D.L ℝ y) {s s' : aux_sym_5046 D.n ℚ_[l]} (i : s * s' = 1)
    (as : aux_sym_2832 D.L (aux_decl_38 ℚ_[l] π) (aux_decl_38 ℚ_[l] π') s) {a : aux_sym_3583 D.n ℚ_[l]} (aux_sym_9440 : a ∈ LinearMap.range (aux_decl_38 ℚ_[l] π).mulVecLin) (aux_sym_2268 : ‖a‖ ≤ 1)
    (h : ∀ b ∈ LinearMap.range (aux_decl_38 ℚ_[l] π).mulVecLin, (ad D.L ℚ_[l] a *ᵥ ad D.L ℚ_[l] a *ᵥ b = 0 → ad D.L ℚ_[l] a *ᵥ b = 0) ∧
      (ad D.L ℚ_[l] a *ᵥ b = 0 → s *ᵥ b = b ∧ ∀ b' ∈ LinearMap.range (aux_decl_38 ℚ_[l] π).mulVecLin, ad D.L ℚ_[l] a *ᵥ b' = 0 →
        ad D.L ℚ_[l] b *ᵥ b' = 0)) {ε : ℝ} (e : 0 < ε) :
    ∃ τ ∈ aux_sym_3254 D l M, ∃ (j : ℕ) (v v' w : aux_sym_5046 D.n ℚ_[l]), 0 < j ∧ v * v' = 1 ∧ aux_sym_2832 D.L (aux_decl_38 ℚ_[l] π) (aux_decl_38 ℚ_[l] π') v ∧ ‖v - 1‖ < ε ∧
      aux_sym_2832 D.L (aux_decl_38 ℚ_[l] π) (aux_decl_38 ℚ_[l] π') w ∧ ‖w - 1‖ < ε ∧ aux_decl_38 ℚ_[l] τ = v * s ^ j * v' * w := by
  have aux_sym_1168 := r.map ℚ_[l]
  obtain ⟨b, aux_sym_8407, dec⟩ := aux_lem_8759 (aux_sym_1168.aux_decl_27 a aux_sym_9440) fun x m => (h x m).1
  have aux_sym_5344 : ∀ (K : Type) [Field K] (P P' : aux_sym_5046 D.n K), AuxNs297 D.L P P' → (aux_sym_9261 D.L K).det ≠ 0 → ∀ x,
      ad D.L K ((P + P' * (1 - P)) *ᵥ x) * P = P * ad D.L K ((P + P' * (1 - P)) *ᵥ x) := fun K _ P P' r u x => by
    rw [add_mulVec, ← mulVec_mulVec, aux_sym_5935, add_mul, mul_add, r.sub, (r.aux_sym_6833 u _).1, (r.aux_sym_6833 u _).2]
  let V : Submodule ℝ (aux_sym_3583 D.n ℝ) := (aux_sym_8611 (aux_decl_38 ℝ π) 0).toSubmodule.comap (aux_sym_5248 D.L ℝ)
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = π + π' * (1 - π) := ⟨_, rfl⟩
  have h_step_49177 : aux_decl_38 ℝ Θ = aux_decl_38 ℝ π + aux_decl_38 ℝ π' * (1 - aux_decl_38 ℝ π) := by rw [hΘ, map_add, map_mul, map_sub, map_one]
  have ty : aux_decl_38 ℝ Θ *ᵥ y = y := by
    rw [h_step_49177, add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, (r.map ℝ).aux_sym_5107 _ ((r.map ℝ).aux_sym_47 ny), add_sub_cancel]
  have aux_sym_5336 : Continuous fun t : aux_sym_3583 D.n ℝ => aux_decl_38 ℝ Θ *ᵥ t := continuous_const.matrix_mulVec continuous_id
  have aux_sym_5270 := (aux_sym_5336.subtype_mk (p := (· ∈ V)) fun t => ⟨h_step_49177 ▸ aux_sym_5344 ℝ _ _ (r.map ℝ) (det_ne_zero_lem_7 D.mem) t, mul_zero _⟩).tendsto' y
    ⟨y, ny, mul_zero _⟩ (Subtype.ext ty)
  have aux_sym_5555 : Tendsto (fun t => ‖aux_decl_38 ℚ_[l] π *ᵥ t - a‖) (𝓝 a) (𝓝 0) :=
    ((continuous_const.matrix_mulVec continuous_id).sub continuous_const).norm.tendsto' a 0
      (norm_eq_zero.2 (sub_eq_zero.2 (aux_sym_1168.aux_sym_208.1 aux_sym_9440)))
  obtain ⟨t, ⟨⟨x, -, hx, aux_sym_8270, aux_sym_4382⟩, pd⟩, d1, d2⟩ := aux_sym_8840 ((aux_sym_5270.eventually (eventually_nhds_eq_zero_of_submodule_lem (V := V) hy (fun x a z b => by
      show ad D.L ℝ (ad D.L ℝ x *ᵥ z) ∈ aux_sym_8611 _ _
      rw [aux_eq_lem_5927]; exact sub_mem ((aux_sym_8611 (aux_decl_38 ℝ π) 0).mul_mem' a b) ((aux_sym_8611 (aux_decl_38 ℝ π) 0).mul_mem' b a)) _ univ_mem)).and
      ((aux_sym_5336.tendsto' y y ty).eventually (eventually_nhds_lem_7 (connectedComponentIn_subset _ _ hy))))
    (((aux_sym_5555.const_mul (b ^ 4)).eventually (gt_mem_nhds ((mul_zero _).trans_lt (pow_pos (aux_sym_6612 (l := l)) 3)))).and
      ((aux_sym_5555.const_mul b).eventually (gt_mem_nhds ((mul_zero _).trans_lt e))))
  simp only [aux_sym_2992] at aux_sym_4382 pd
  obtain ⟨v, ⟨aux_sym_6589, ev⟩, aux_sym_3308⟩ := norm_le_lem_16 aux_sym_9440 ⟨_, rfl⟩ aux_sym_1168.aux_decl_27 aux_sym_8407 aux_sym_2268 (fun x m z m' => ((h x m.1).2 m.2).2 z m'.1 m'.2) dec d1.le
  obtain ⟨v', aux_sym_1850, -⟩ := norm_le_lem_54 aux_sym_6589
  have aux_sym_7835 := aux_lem_18617 aux_sym_6589 fun x m => aux_sym_1168.aux_lem_260 (aux_sym_1168.aux_sym_208.1 m)
  have aux_sym_795 := mul_eq_one_comm.1 aux_sym_1850
  have aux_sym_4826 := hΘ ▸ aux_sym_5344 ℚ _ _ r (det_ne_zero_lem_7 D.mem) t
  have aux_sym_8706 : ∀ z, aux_decl_38 ℚ_[l] π *ᵥ z = z → (ad D.L ℚ_[l] fun i => ((Θ *ᵥ t) i : ℚ_[l])) *ᵥ z = 0 →
      ∃ u ∈ LinearMap.range (aux_decl_38 ℚ_[l] π).mulVecLin ⊓ aux_sym_6806 D.L a, v *ᵥ u = z := fun z m hz => ev.ge ⟨aux_sym_1168.aux_sym_208.2 m, by
    rwa [← aux_sym_1168.act' (by rw [← aux_eq_lem_672, ← map_mul, aux_sym_4826, map_mul]) m, aux_sym_2992, mulVec_mulVec, hΘ, mul_add, ← mul_assoc, r.o, zero_mul, add_zero,
      r.id, ← aux_sym_2992] at hz⟩
  obtain ⟨τ, h_step_54365, j, w, aux_sym_3336, aux_sym_7481, aux_sym_1254, h_step_19898⟩ := norm_lt_of_coprime_lem r mk M0 c hx aux_sym_4826 aux_sym_8270.1 aux_sym_4382 pd (s := v * s * v') (s' := v * s' * v')
    (by rw [mul_assoc, mul_assoc v s', ← mul_assoc v', aux_sym_795, one_mul, mul_assoc, ← mul_assoc s, i, one_mul, aux_sym_1850])
    ((aux_sym_7835.mul as).mul (aux_sym_7835.aux_decl_130 aux_sym_1850)) (fun z m hz => by
      obtain ⟨u, mu, rfl⟩ := aux_sym_8706 z m hz
      refine ⟨by rw [mulVec_mulVec, mul_assoc, aux_sym_795, mul_one, ← mulVec_mulVec, ((h u mu.1).2 mu.2).1], fun z' m' hz' => ?_⟩
      obtain ⟨u', mu', rfl⟩ := aux_sym_8706 z' m' hz'
      rw [← aux_sym_6589.1.aux_sym_1028, ((h u mu.1).2 mu.2).2 u' mu'.1 mu'.2, mulVec_zero]) e
  exact ⟨τ, h_step_54365, j, v, v', w, aux_sym_3336, aux_sym_1850, aux_sym_7835, aux_sym_3308.trans_lt d2, aux_sym_7481, aux_sym_1254, by rw [h_step_19898, aux_eq_lem_13971 aux_sym_1850 aux_sym_795]⟩

omit [Fact l.Prime] in
theorem submodule_iff_lem_2 {K : Type} [Field K] [CharZero K] {U : aux_sym_5898 D.n} (h : ∀ x, x ∈ U ↔ π *ᵥ x = x) {z : aux_sym_3583 D.n K} :
    z ∈ Submodule.span K ((fun (x : aux_sym_3583 D.n ℚ) i => (x i : K)) '' (U : Set _)) ↔ aux_decl_38 K π *ᵥ z = z :=
  ⟨fun m => (Submodule.span_le (p := LinearMap.eqLocus (aux_decl_38 K π).mulVecLin LinearMap.id)).2 (by
    rintro _ ⟨x, m, rfl⟩; exact (aux_sym_2992 π x).trans (by rw [(h x).1 m]; rfl)) m,
    fun e => aux_sym_4674.2 fun φ => (h _).2 (by rw [← eq_of_linear_map_lem_21, e])⟩

omit [Fact l.Prime] in
theorem aux_lem_9295 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (aux_sym_2926 : submoduleDef_81) (aux_sym_3555 : aux_sym_9078.auxDef_12687) (aux_sym_1247 : aux_sym_9078.AuxNs459) : submodulePrimeCoprimeDef := by
  intro D U y l _ M Z₀ ht M0 c mZ h_step_34823 ε₀ e₀
  have p0 := (Fact.out : l.Prime).pos
  obtain ⟨π, π', r, mU, aux_sym_10237⟩ := aux_lem_11960 aux_sym_10256 aux_sym_5655 ht
  have aux_sym_1168 := r.map ℚ_[l]
  have ny := (r.map ℝ).aux_sym_9307 (det_ne_zero_lem_7 D.mem) (y := y) fun x => (submodule_iff_lem_2 mU).1 (aux_sym_10238 ht.1.2.2 _ ((submodule_iff_lem_2 mU).2 ((r.map ℝ).pp x)))
  obtain ⟨C, hC⟩ : ∃ C : Submonoid (aux_sym_5046 D.n ℚ_[l]), ∀ g, g ∈ C ↔
      g ∈ closure (aux_sym_7331 D.L (aux_decl_38 ℚ_[l] π) (aux_decl_38 ℚ_[l] π') (aux_decl_215 l D M) : Set (aux_sym_5046 D.n ℚ_[l])) :=
    ⟨(aux_sym_7331 D.L _ _ (aux_decl_215 l D M)).topologicalClosure, fun _ => Iff.rfl⟩
  obtain ⟨ε, e, e1, aux_sym_4533⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ g, aux_sym_2832 D.L (aux_decl_38 ℚ_[l] π) (aux_decl_38 ℚ_[l] π') g → ‖g - 1‖ < ε → g ∈ C := by
    obtain ⟨ε, e, H⟩ := norm_le_of_submodule_lem_3 (l := l) r M0 fun x m => aux_sym_2926 D U y π π' ht r mU aux_sym_10237 x ((mU x).2 m)
    refine ⟨min ε 1, lt_min e one_pos, min_le_right _ _, fun g a d => (hC g).2 (Metric.mem_closure_iff.2 fun ε' e' => ?_)⟩
    obtain ⟨g', ⟨_, ⟨γ, m, rfl⟩, k⟩, d'⟩ := H g a (d.le.trans (min_le_left _ _)) ε' e'
    exact ⟨g', ⟨_, ⟨_, aux_mem_lem_1615 p0 m, (E.PadicMatrixNs.aux_eq_lem_14678 γ).symm⟩, k⟩, by rwa [dist_comm, dist_eq_norm]⟩
  have h_step_31817 : ∀ g g', aux_sym_2832 D.L (aux_decl_38 ℚ_[l] π) (aux_decl_38 ℚ_[l] π') g → ‖g - 1‖ < ε → g * g' = 1 → g' ∈ C := fun g g' a d i => by
    obtain ⟨_, i', -, n'⟩ := aux_lem_8628 (d.trans_le e1)
    rw [← left_inv_eq_right_inv (mul_eq_one_comm.1 i) i'] at n'
    refine aux_sym_4533 g' (a.aux_decl_130 i) ?_
    rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
    exact (aux_sym_10648 n' _).trans_lt d
  have main : ∀ Z, aux_decl_38 ℚ_[l] π *ᵥ Z = Z → IsNilpotent (ad D.L ℚ_[l] Z) → IsNilpotent.exp (ad D.L ℚ_[l] Z) ∈ C := fun Z mZ nil => by
    obtain ⟨h, li, t, aux_sym_5944⟩ := aux_decl_237 D.mem aux_sym_1168 mZ nil
    obtain ⟨a, aux_sym_9440, ha⟩ := aux_eq_zero_lem_650 aux_sym_1168.aux_decl_27 (fun y m k => aux_eq_zero_lem_341 (det_ne_zero_lem_7 D.mem) fun x => by
      rw [← aux_sym_1168.aux_sym_208.1 m, ← aux_sym_1168.aux_decl_12, aux_eq_lem_3627]; exact k _ ⟨_, rfl⟩) (h := aux_decl_38 ℚ_[l] π *ᵥ h) ⟨_, rfl⟩
    obtain ⟨k, hk⟩ := (aux_decl_442 (l := l) ‖a‖ one_pos).exists
    have t0 : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero k aux_sym_7933
    have aux_sym_8905 : ∀ (j : ℕ) b, aux_decl_38 ℚ_[l] π *ᵥ b = b → ad D.L ℚ_[l] (aux_decl_38 ℚ_[l] π *ᵥ h) ^ j *ᵥ b = ad D.L ℚ_[l] h ^ j *ᵥ b := fun j => by
      induction j with
      | zero => simp
      | succ j ih => intro b m; rw [pow_succ, pow_succ, ← mulVec_mulVec, ← mulVec_mulVec, aux_sym_1168.act' li.1 m, ih _ (aux_sym_1168.aux_sym_1028 li.1 m)]
    have aux_sym_1524 : ∀ (s : aux_sym_5046 D.n ℚ_[l]) (u : ℚ_[l]), aux_sym_10576 D.L s → (∀ k, ∀ w ∈ aux_sym_7418 (ad D.L ℚ_[l] h) k, s *ᵥ w = u ^ k • w) →
        aux_sym_2832 D.L (aux_decl_38 ℚ_[l] π) (aux_decl_38 ℚ_[l] π') s := fun s u as hs => ⟨as, eq_of_i_sup_lem_3 t fun k w m => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hs k w m, mulVec_smul]
      exact hs k _ (aux_iff_lem_1556.2 (by rw [mulVec_mulVec, li.1, ← mulVec_mulVec, aux_iff_lem_1556.1 m, mulVec_smul])), ext_iff_mulVec.2 fun x => by
      rw [← mulVec_mulVec, hs 0 _ (aux_iff_lem_1556.2 (by rw [mulVec_mulVec, li.2]; simp)), zpow_zero, one_smul]⟩
    obtain ⟨s, as, hs⟩ := eq_of_i_sup_lem t (aux_sym_7933 (l := l))
    obtain ⟨s', aux_sym_859, hs'⟩ := eq_of_i_sup_lem t (inv_ne_zero (aux_sym_7933 (l := l)))
    have i : s * s' = 1 := eq_of_i_sup_lem_3 t fun k w m => by
      rw [← mulVec_mulVec, hs' k w m, mulVec_smul, hs k w m, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ aux_sym_7933, _root_.one_zpow,
        one_smul, one_mulVec]
    have aux_sym_9569 : ∀ (s s' : aux_sym_5046 D.n ℚ_[l]) (u : ℚ_[l]), s * s' = 1 → aux_sym_10576 D.L s → (∀ k, ∀ w ∈ aux_sym_7418 (ad D.L ℚ_[l] h) k, s *ᵥ w = u ^ k • w) →
        ∃ j, 0 < j ∧ s ^ j ∈ C := fun s s' u i as hs => by
      obtain ⟨τ, m, j, v, v', w, aux_sym_3336, aux_sym_1850, aux_sym_7835, aux_sym_3308, aux_sym_7481, aux_sym_1254, e2⟩ := norm_lt_of_linear_map_coprime_lem r (R.aux_lem_14144 aux_sym_3555 aux_sym_1247 _) M0 c ht.1.1 ny i (aux_sym_1524 s u as hs)
        (Submodule.smul_mem _ ((l : ℚ_[l]) ^ k) aux_sym_9440) (by rw [norm_smul, norm_pow]; exact hk.le) (fun b aux_sym_9404 => by
          simp only [aux_sym_8511, smul_mulVec, mulVec_smul, smul_eq_zero_iff_right t0]
          refine ⟨(ha b aux_sym_9404).1, fun z => ⟨?_, ((ha b aux_sym_9404).2 z).2⟩⟩
          obtain ⟨j, hj⟩ := ((ha b aux_sym_9404).2 z).1
          rw [hs 0 b (mem_of_i_sup_lem_2 t j (aux_sym_8905 j b (aux_sym_1168.aux_sym_208.1 aux_sym_9404) ▸ hj)), zpow_zero, one_smul]) e
      obtain ⟨w', aux_sym_5892, -⟩ := aux_lem_8628 (aux_sym_1254.trans_le e1)
      have := C.mul_mem (h_step_31817 v v' aux_sym_7835 aux_sym_3308 aux_sym_1850) (C.mul_mem (C.mul_mem ((hC _).2 (subset_closure ⟨_, ⟨τ, m, rfl⟩,
        e2 ▸ ((aux_sym_7835.mul ((aux_sym_1524 s u as hs).pow j)).mul (aux_sym_7835.aux_decl_130 aux_sym_1850)).mul aux_sym_7481, 1, aux_sym_1100.aux_sym_62, (mul_one _).symm⟩)) (h_step_31817 w w' aux_sym_7481 aux_sym_1254 aux_sym_5892))
        (aux_sym_4533 v aux_sym_7835 aux_sym_3308))
      rw [e2, mul_assoc _ w, aux_sym_5892, mul_one, mul_assoc _ v', mul_eq_one_comm.1 aux_sym_1850, mul_one, ← mul_assoc, mul_eq_one_comm.1 aux_sym_1850,
        one_mul] at this
      exact ⟨j, aux_sym_3336, this⟩
    obtain ⟨j, aux_sym_3336, aux_sym_4182⟩ := aux_sym_9569 s s' _ i as hs
    obtain ⟨j', h_step_105, h_step_17551⟩ := aux_sym_9569 s' s _ (mul_eq_one_comm.1 i) aux_sym_859 hs'
    have e2 : ∀ i : ℕ, s ^ i *ᵥ Z = (l : ℚ_[l]) ^ (2 * i) • Z := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ s, ← mulVec_mulVec, hs 2 Z aux_sym_5944, mulVec_smul, ih, smul_smul, zpow_ofNat, ← pow_add, add_comm, mul_add]
    obtain ⟨N, hN⟩ := eventually_atTop.1 (aux_decl_442 (l := l) ‖Z‖ (lt_min e (pow_pos (aux_sym_6612 (l := l)) 2)))
    have d := hN (2 * (j * j' * N)) ((Nat.le_mul_of_pos_left N (mul_pos aux_sym_3336 h_step_105)).trans (Nat.le_mul_of_pos_left _ two_pos))
    rw [← norm_pow, ← norm_smul, ← e2] at d
    obtain ⟨h1, h2, -⟩ := norm_exp_le_lem_37 (L := D.L) (aux_sym_1168.aux_sym_208.2 (by rw [e2, mulVec_smul, mZ])) (d.le.trans (min_le_right _ _))
    have m1 := aux_sym_4533 _ (aux_lem_18617 h1 fun x m => aux_sym_1168.aux_lem_260 (aux_sym_1168.aux_sym_208.1 m)) (h2.trans_lt (d.trans_le (min_le_left _ _)))
    have aux_sym_10199 := pow_mul_pow_eq_one (j * j' * N) i
    rw [(aux_lem_987 as _).aux_eq_lem_13733 aux_sym_10199, norm_exp_eq_lem_8 nil aux_sym_10199] at m1
    have aux_sym_1112 := C.pow_mem aux_sym_4182 (j' * N)
    have aux_sym_9946 := C.pow_mem h_step_17551 (j * N)
    rw [← pow_mul, ← mul_assoc] at aux_sym_1112 aux_sym_9946
    rw [mul_comm j'] at aux_sym_9946
    have := C.mul_mem aux_sym_9946 (C.mul_mem m1 aux_sym_1112)
    rwa [mul_assoc _ (s' ^ _), mul_eq_one_comm.1 aux_sym_10199, mul_one, ← mul_assoc, mul_eq_one_comm.1 aux_sym_10199, one_mul] at this
  obtain ⟨N, hN⟩ := (aux_decl_442 (l := l) ‖IsNilpotent.exp (ad D.L ℚ_[l] Z₀)‖ e₀).exists
  obtain ⟨Z, rfl⟩ : ∃ Z, Z₀ = (l : ℚ_[l]) ^ N • Z := ⟨_, (smul_inv_smul₀ (pow_ne_zero N aux_sym_7933) _).symm⟩
  have nil : IsNilpotent (ad D.L ℚ_[l] Z) := by
    have := h_step_34823.smul ((l : ℚ_[l]) ^ N)⁻¹
    rwa [aux_sym_8511, inv_smul_smul₀ (pow_ne_zero N aux_sym_7933)] at this
  have aux_sym_2 : ∀ m : ℕ, IsNilpotent.exp (ad D.L ℚ_[l] Z) ^ m = IsNilpotent.exp (ad D.L ℚ_[l] ((m : ℚ_[l]) • Z)) := fun m => by
    rw [aux_sym_8511]
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, Nat.cast_succ, add_smul, one_smul, IsNilpotent.exp_add_of_commute ((Commute.refl _).smul_left _)
        (nil.smul _) nil]
  rw [← Nat.cast_pow, ← aux_sym_2] at hN ⊢
  obtain ⟨_, d, _, ⟨α, m, rfl⟩, a, ζ, z, rfl⟩ := mem_closure_iff_nhds.1 ((hC _).1 (main Z (smul_right_injective _ (pow_ne_zero N (aux_sym_7933 (l := l)))
    ((mulVec_smul _ _ _).symm.trans ((submodule_iff_lem_2 mU).1 mZ))) nil)) _ (Metric.tendsto_nhds.1 ((continuous_pow (l ^ N)).tendsto _) ε₀ e₀)
  obtain ⟨-, ζ', z', i⟩ := z.aux_decl_130
  obtain ⟨β, aux_sym_1920, eβ⟩ := (aux_decl_215 l D M).pow_mem ⟨α, m, rfl⟩ (l ^ N)
  have h_step_18317 := eβ ▸ a.pow (l ^ N)
  have inj : Function.Injective (aux_decl_38 (n := D.n) ℚ_[l]) := Matrix.map_injective Rat.cast_injective
  have aux_sym_8407 : β * π = π * β := inj (by rw [map_mul, map_mul, h_step_18317.2.1])
  have aux_sym_6691 : β * π' = π' := inj (by rw [map_mul, h_step_18317.2.2])
  obtain ⟨-, β', -, h_step_11483, -⟩ := (aux_iff_lem_1976 p0).1 aux_sym_1920
  refine ⟨β, aux_sym_1920, fun x k => by rw [← (aux_sym_10237 x).1 k, mulVec_mulVec, aux_sym_6691], Submodule.eq_of_le_of_finrank_eq (by
    rintro _ ⟨x, k, rfl⟩
    exact (mU _).2 (by rw [mulVecLin_apply, mulVec_mulVec, ← aux_sym_8407, ← mulVec_mulVec, (mU x).1 k])) (aux_sym_6457 fun x _ k => by
      rw [← one_mulVec x, ← mul_eq_one_comm.1 h_step_11483, ← mulVec_mulVec, k, mulVec_zero]), (aux_sym_580 e₀).1 ?_⟩
  rw [Set.mem_setOf_eq, dist_eq_norm, Commute.mul_pow (z.2.2 _ a), eβ] at d
  generalize IsNilpotent.exp (ad D.L ℚ_[l] Z) ^ l ^ N = G at d hN
  rw [show aux_sym_274 β - G = (aux_decl_38 ℚ_[l] β * ζ ^ l ^ N - G) * ζ' ^ l ^ N + G * (ζ' ^ l ^ N - 1) by
    rw [sub_mul, mul_assoc, pow_mul_pow_eq_one _ i, mul_one, mul_sub, mul_one, sub_add_sub_cancel]; rfl]
  refine (norm_add_le_max _ _).trans_lt (max_lt ((aux_sym_10648 (pow_mem (S := aux_decl_65 D.n l) z'.aux_decl_130.1 _) _).trans_lt d)
    ((norm_mul_le _ _).trans_lt (lt_of_le_of_lt ?_ hN)))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_le_lem_148 z'.2.1 N).trans (pow_le_pow_of_le_one aux_sym_6612.le aux_decl_167.le N.le_succ)) (norm_nonneg _)

end aux_sym_6671.aux_sym_3065.A
