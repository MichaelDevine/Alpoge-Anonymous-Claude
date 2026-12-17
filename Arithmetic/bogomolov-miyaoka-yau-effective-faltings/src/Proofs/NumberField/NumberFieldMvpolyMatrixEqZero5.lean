import Proofs.NumberField.NumberFieldMvpolyMatrix74
import Proofs.NumberField.NumberFieldMatrixLinearMapEq8

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace AuxNs4304

section
open Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : intermediateFieldDef_80} {e : auxDef_6726 →+* ℂ}
    {C : Type} [AddCommGroup C]
  {j : auxDef_5114 (Fin g) →+ C} {σ : RingAut ℂ} {φ : ringHomSubgroupDef_2 (e '' K) →* Module.End ℤ C}

private theorem matrix_linear_map_eq_zero_lem_2 (h : AuxNs446.AuxNs3308 Ω j φ) (hσ : ∀ z ∈ K,
    σ (e z) = e z) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (auxDef_5114 (Fin g)))
      (u : auxDef_5114 (Fin g) → auxDef_246 (Fin g) 4 → ℂ),
      H.IsHermitian ∧ (∀ a b, B a b = (matrixComplexDef_46 H (matrixComplexDef_131 Ω a) (matrixComplexDef_131 Ω b)).im) ∧
        Continuous u ∧
      (∀ l, j l = 0 → ∀ a, u (a + l) =
        Complex.exp (Real.pi * (matrixComplexDef_46 H (matrixComplexDef_131 Ω a) (matrixComplexDef_131 Ω l) + matrixComplexDef_46
          H (matrixComplexDef_131 Ω l) (matrixComplexDef_131 Ω l) / 2)) • u a) ∧
      (∀ a a', φ ⟨σ, AuxNs446.aux_mem_lem_1513 hσ⟩ (j a) = j a' → ∃ c : ℂ,
        (fun b => σ (auxDef_6720 4 Ω a b)) = c • u a') ∧ AuxNs446.linearMapComplexDef_48 j φ B σ := by
  classical
  obtain ⟨P, hP⟩ := h.sg.complex_eq_lem_496
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : submoduleComplexDef_20 Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := aux_eq_lem_12601 (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (aux_sym_1429 l) = 0 ↔ ‖P.symm (P (aux_sym_1429 l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i =>
        k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (prodDef_8 g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (prodDef_8 g i), map_smul,
        map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (aux_mem_lem_921 i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × auxDef_5114 (Fin g)) :=
    ((φ ⟨σ, AuxNs446.aux_mem_lem_1513 hσ⟩).toAddMonoidHom.comp
      (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have aux_sym_6281 {z a} :
    (z, a) ∈ G ↔ φ ⟨σ, AuxNs446.aux_mem_lem_1513 hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : AuxNs446.AuxNs1818 Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (AuxNs446.aux_exists_lem_344 h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (AuxNs446.aux_exists_lem_344 h hσ a).1.elim fun a' k => ⟨P a', aux_sym_6281.2 (by
      rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [aux_sym_6281, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [aux_sym_6281, map_zero, map_zero,
      map_eq_zero_iff _ (AuxNs446.aux_injective_lem_114 _)]; rfl,
    fun x => (h.aux_sym_5811 ⟨σ, AuxNs446.aux_mem_lem_1513 hσ⟩ x).imp fun q k =>
      k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, aux_sym_6746, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := cg.matrix_linear_map_ne_zero_lem_3
  let A : LinearMap.BilinForm ℝ (auxDef_5114 (Fin g)) :=
    LinearMap.mk₂ ℝ (fun a b => (matrixComplexDef_46 H (P a) (P b)).im)
    (fun _ _ _ => by simp [matrixComplexDef_46, mulVec_add]) (fun _ _ _ => by
      simp [matrixComplexDef_46, mulVec_smul])
    (fun _ _ _ => by simp [matrixComplexDef_46]) fun _ _ _ => by simp [matrixComplexDef_46]
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := aux_sym_1492 0 0 G.zero_mem
    exact (aux_lem_5580 h.sg).ne 0 (funext fun b => by
      simpa [z] using congrFun hc b)
  have int : AuxNs446.auxDef_13581 j A :=
    fun a ha b hb => (AuxNs904.eq_zero_of_complex_lem aux_sym_6746 lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨H, A, ϑ ∘ P, aux_sym_6746.aux_sym_8293, fun a b => hP ▸ rfl, aux_sym_6746.diff.continuous.comp P.continuous,
    fun l hl a => (congrArg ϑ (map_add P a l)).trans (hP ▸ aux_sym_1323 (P l) ⟨l, hl, rfl⟩ (P a)),
    fun a a' k => aux_sym_1492 _ a (aux_sym_6281.2 (by rw [P.symm_apply_apply, k])),
      AuxNs446.of_linear_map_lem_9 hσ int fun n n0 => ?_⟩
  obtain ⟨U, d, hU⟩ := aux_sym_4257 n n0
  have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
  exact ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, fun a ha =>
    ⟨⟨AuxNs446.aux_mem_lem_1513 hσ, (hU a ha).1⟩, fun b hb =>
    ((hU a ha).2.2 b hb).trans (by rw [← p a, ← p b]; rfl)⟩⟩

private theorem of_complex_continuous_lem_14 (h : AuxNs446.AuxNs3308 Ω j φ) (hσ : ∀ z ∈ K,
    σ (e z) = e z) {w : auxDef_5114 (Fin g) → auxDef_246 (Fin g) 4 → ℂ}
    (hw : Continuous w) (period : ∀ l, j l = 0 → ∀ a,
      w (a + 4 • l) = complexExpDef_7 (16 * auxDef_850 a (4 • l)) • w a)
    (k : ∀ a a', φ ⟨σ, AuxNs446.aux_mem_lem_1513 hσ⟩ (j a) = j a' → ∃ c : ℂ,
      (fun b => σ (auxDef_6720 4 Ω (4 • a) b)) = c • w (4 • a')) :
    AuxNs446.linearMapComplexDef_48 j φ (linearMapDef_125 g) σ := by
  obtain ⟨H, B, u, aux_sym_8293, hB, hu, q₁, q₂, pair⟩ := matrix_linear_map_eq_zero_lem_2 h hσ
  obtain ⟨P, hP⟩ := h.sg.complex_eq_lem_496
  obtain ⟨m, m₀, hm⟩ := h.ker.2
  have factor (a') : w a' ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ u a' = c • w a' := by
    obtain ⟨a', rfl⟩ : ∃ x, 4 • x = a' := ⟨_, aux_eq_lem_1453 four_ne_zero a'⟩
    obtain ⟨a, _, ha⟩ := (AuxNs446.aux_exists_lem_344 h hσ a').2
    obtain ⟨c, hc⟩ := k a a' ha
    obtain ⟨d, hd⟩ := q₂ (4 • a) (4 • a') (by rw [map_nsmul, map_nsmul, map_nsmul, ha])
    generalize 4 • a = a at hc hd
    have ne : (fun b => σ (auxDef_6720 4 Ω a b)) ≠ 0 := fun z =>
      h.sg.aux_ne_zero_lem_59 (by decide) four_ne_zero a (funext fun b => by
        simpa using congrFun z b)
    have d₀ := left_ne_zero_of_smul (hd ▸ ne)
    exact ⟨right_ne_zero_of_smul (hc ▸ ne), d⁻¹ * c,
      mul_ne_zero (inv_ne_zero d₀) (left_ne_zero_of_smul (hc ▸ ne)),
      by rw [mul_smul, ← hc, hd, inv_smul_smul₀ d₀]⟩
  choose ne c c₀ hc using factor
  let β (l a : auxDef_5114 (Fin g)) : ℂ :=
    Real.pi * (matrixComplexDef_46 H (matrixComplexDef_131 Ω a) (matrixComplexDef_131 Ω l) + matrixComplexDef_46 H
    (matrixComplexDef_131 Ω l) (matrixComplexDef_131 Ω l) / 2) -
    Real.pi * Complex.I * (16 * auxDef_850 a l)
  have hβ (l) : Continuous (β l) := by
    simp only [β, auxDef_850, matrixComplexDef_46, ← hP]
    fun_prop
  have mult {l} (hl : j l = 0) (a) : c (a + 4 • l) = Complex.exp (β (4 • l) a) * c a := by
    have e := hc (a + 4 • l)
    rw [q₁ _ (by rw [map_nsmul, hl, smul_zero]), period l hl, hc, smul_smul, smul_smul] at e
    rw [Complex.exp_sub, div_mul_eq_mul_div, eq_div_iff (Complex.exp_ne_zero _)]
    exact (smul_left_injective ℂ (ne _) e).symm
  refine aux_eq_lem_6334 (A := B) (A' :=
    linearMapDef_125 g) (mul_ne_zero four_ne_zero m₀) (fun i i' => ?_) ▸ pair
  have key := eq_of_complex_continuous_lem_15 (continuous_of_complex_lem_6 hu hw ne hc) c₀ (hβ _) (hβ _)
    (mult (hm _ (aux_mem_lem_921 i')))
    (mult (hm _ (aux_mem_lem_921 i)))
  rw [mul_smul, mul_smul, hB]
  generalize 4 • m • prodDef_8 g i = x at key
  generalize 4 • m • prodDef_8 g i' = y at key
  have zero (a : auxDef_5114 (Fin g)) :
    auxDef_850 0 a = 0 ∧ matrixComplexDef_46 H (matrixComplexDef_131 Ω 0) (matrixComplexDef_131 Ω a) = 0 :=
    ⟨by simp [auxDef_850], by simp [← hP, matrixComplexDef_46]⟩
  simp only [β, zero, aux_eq_lem_15463 (a := y) (b := x),
    complex_eq_lem_406 aux_sym_8293 (matrixComplexDef_131 Ω x) (matrixComplexDef_131 Ω y)] at key
  replace key := congrArg Complex.im key
  refine mul_left_cancel₀ Real.pi_ne_zero ?_
  change _ = Real.pi * (16 * auxDef_850 x y)
  simp at key
  linarith

end

open Matrix

variable {K : intermediateFieldDef_13} [NumberField K] {A B : SchemeStruct7 K} {e : aux_sym_7787 →+* ℂ}
    {g q k m m' : ℕ} {F : AuxNs4899 A e g}
  {F' : AuxNs4899 B e g} {Y : AuxNs852 g q m (AuxNs3789 A (e.comp (algebraMap K aux_sym_7787)))
    (ringHomSubgroupDef (e '' K))}
  {Y' : AuxNs852 g q m' (AuxNs3789 B (e.comp (algebraMap K aux_sym_7787))) (ringHomSubgroupDef (e '' K))}

theorem AuxNs4899.AuxNs3886.of_exp_lem_10 (h : F.AuxNs3886 Y) {N T E χ}
    (map : ∀ a, Y.cover.map a = F.exp (N *ᵥ matrixComplexDef_131 Y.cover.Ω a))
      (form : F.AuxNs2025 Y.cover.Ω N T E) (hχ : AuxNs947 χ)
    (s : auxDef_1946 K) : AuxNs3118 (F.law s) (χ s) E E := by
  obtain ⟨⟨N', hN', map'⟩, mor⟩ := h
  have t : AuxNs4048.AuxNs4145 (AuxNs4048.auxDef_3296 A) Y.cover.Ω Y.cover.map :=
    ⟨F.dim_eq, Y.cover.aux_sym_5808,
    ⟨fun a z => aux_iff_lem_1042.2 (Y.cover.integral a z), q, Y.cover.ne_zero, fun l hl =>
      (aux_iff_lem_1042.1 hl).elim fun l' k => k ▸ Y.cover.exponent l'⟩, _, F.parameter,
        F.exp, N',
    ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩, hN', map'⟩
  obtain ⟨φ, ga, h_step_35173, key⟩ := complex_eq_lem_703 t
  obtain ⟨σ, hσ⟩ := complex_eq_of_ring_hom_lem_10 e s.1
  have fix : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, s.2 z hz]
  choose L hL using fun b : auxDef_246 (Fin g) 4 =>
    Y.aux_sym_2293.complex_eq_lem_562 (t := auxDef_9866 b) fun y hy => by
    obtain ⟨l, rfl⟩ := Y.cover.integral y hy
    rw [aux_eq_lem_14743, smul_smul, aux_eq_lem_8181,
      aux_eq_lem_11825]
    generalize (auxDef_12637 b).1 ⬝ᵥ l.2 - (auxDef_12637 b).2 ⬝ᵥ l.1 = n
    exact ⟨4 * n, by push_cast; ring⟩
  have pair := of_complex_continuous_lem_14 ga fix (w := fun a b => ∑ i, σ (L b i) * Y.ψ i (4 • a))
    (continuous_pi fun b => continuous_finsetSum _ fun i _ => continuous_const.mul
      ((Y.aux_sym_2293.isTheta i).1.continuous_lem_6.comp (continuous_nsmul 4)))
    (fun l hl a => funext fun b => by
      rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← congrFun ((Y.aux_sym_2293.isTheta i).2 l hl) (4 • a), aux_decl_655,
        ← mul_assoc (complexExpDef_7 _), ← eq_of_complex_lem_1045,
        smul_add, smul_smul, aux_eq_lem_15744, aux_eq_lem_9137,
          aux_eq_lem_9137, aux_eq_lem_15463 (a := l),
        eq_of_complex_lem_233 (t := 0) 0 (by push_cast; ring), aux_eq_lem_15405, one_mul]
      rfl)
    fun a a' ha => by
      obtain ⟨c, hc⟩ :=
        Y.conjugate ⟨σ, AuxNs446.aux_mem_lem_1513 fix⟩ a a'
        (.trans (AuxNs3789.ext ((mor _ _).trans (h_step_35173 _ _).symm)) ha)
      refine ⟨c, funext fun b => ?_⟩
      rw [auxDef_6720, hL, Nat.cast_smul_eq_nsmul, smul_smul, smul_smul, dotProduct, map_sum,
        Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_mul, mul_left_comm]
        exact congrArg _ (hc i)
  refine of_matrix_lem_237 fun n => (matrix_eq_of_linear_map_complex_lem (T := T.toLinearMap) hχ hσ
    (fun x => (map _).trans (congrArg F.exp (form.linear x))) form.form (fun x y => ?_)
    (key σ ⟨s.1, s.2⟩ _ hσ pair) n).imp fun _ h => h.2
  rw [show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from ext fun a b =>
    Int.cast_mul 16 (E a b), smul_mulVec,
    dotProduct_smul, ← form.form]
  rfl

end AuxNs4304

end

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix MvPolynomial AuxNs852

variable {K : intermediateFieldDef_13} {e : aux_sym_7787 →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C]
    [AddCommGroup C']
  {Y : AuxNs852 g q m C (ringHomSubgroupDef (e '' K))} {Y' : AuxNs852 g q m' C'
    (ringHomSubgroupDef (e '' K))} {c : AuxNs5881 g k m}
  {c' : AuxNs5881 g k m'}

theorem AuxNs5881.AuxNs442.symm {S} (h : c.AuxNs442 c' K q d S) :
    c'.AuxNs442 c K q d (Prod.swap ⁻¹' S) := by
  obtain ⟨⟨p, hp, z₁, z₂⟩, double, aux_sym_940, forward, backward⟩ := h
  refine ⟨⟨p.swap, hp, z₂, z₁⟩, fun p hp => ?_, fun s p hp => ?_, backward, forward⟩
  · obtain ⟨p', hp', u, v⟩ := double _ hp
    exact ⟨p'.swap, hp', v, u⟩
  · obtain ⟨p', hp', u, v⟩ := aux_sym_940 s _ hp
    exact ⟨p'.swap, hp', v, u⟩

private theorem aux_eq_lem_15876 (l : auxDef_13180 g k) :
    auxDef_4250 l = ((16 * aux_sym_608 g k : ℕ) : ℝ)⁻¹ • aux_sym_1429 (auxDef_12637 l) := by
  rw [auxDef_4250, aux_decl_185, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem aux_eq_zero_lem_181 {l : auxDef_13180 g k} (h : auxDef_12637 l = 0) :
    auxDef_4250 l = 0 := by
  rw [aux_eq_lem_15876, h, aux_eq_zero_lem_1519, smul_zero]

private theorem aux_eq_lem_11839 (k₀ : k ≠ 0) (hq : q ∣ k) {l l' : auxDef_13180 g k}
    (h : ∃ t, auxDef_12637 l' = 2 • (auxDef_12637 l + (8 * k * aux_sym_608 g k) • t)) :
    Y.cover.map (auxDef_4250 l') = 2 • Y.cover.map (auxDef_4250 l) := by
  obtain ⟨t, h⟩ := h
  rw [aux_eq_lem_3113 k₀ hq (x := 2 • auxDef_12637 l) (t := t) (by
    rw [h, smul_add, smul_smul]; congr 2; ring), ← map_nsmul,
    aux_eq_lem_15876, smul_comm 2, show aux_sym_1429 (2 • auxDef_12637 l) = 2 • aux_sym_1429
      (auxDef_12637 l) from map_nsmul (auxDef_1591 g) 2 _]

private theorem aux_eq_lem_10613 (t : Y.AuxNs1323 e c) {σ : ringHomSubgroupDef (e '' K)}
    {s : RingAut aux_sym_7787}
    (hs : ∀ x, σ.1 (e x) = e (s x)) {l l' : auxDef_13180 g k} (h : c.aux_sym_9908 s l l') :
    Y.action σ (Y.cover.map (auxDef_4250 l)) = Y.cover.map (auxDef_4250 l') :=
  complex_iff_lem_9.2 ((aux_iff_lem_1584 (aux_ne_zero_lem_1044 _)).2 fun i j => by
    simp only [t.aux_sym_9165, hs, ← map_mul, h i j])

private theorem aux_lem_33279 {R : ℕ} (k₀ : k ≠ 0) (dvd : q * q * R.factorial ∣ k) {S : Set C}
    (h : ∀ l : auxDef_13180 g k, (∃ t, auxDef_12637 l = q • t) → Y.cover.map (auxDef_4250 l) ∈ S) :
      Y.IsDense R S := by
  intro r hr Q hQ zero a
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  have M₀ : aux_sym_608 g k ≠ 0 := by
    unfold aux_sym_608 auxDef_1742
    positivity
  have := NeZero.mk (mul_ne_zero (mul_ne_zero (by decide : 16 ≠ 0) k₀) M₀)
  obtain ⟨u, hu⟩ := dvd
  have hM : aux_sym_608 g k = q * (16 * q * R.factorial * (u * auxDef_1742 g (16 * k))) := by
    rw [aux_sym_608]
    nth_rw 1 [hu]
    ring
  suffices (fun x => eval (Y.ψ · x) Q) = 0 from congrFun this (16 • a)
  by_contra F₀
  obtain ⟨l, hl⟩ := (AuxNs6166.eval (w := 1) (x := fun x i => Y.ψ i x)
    (fun i => (Y.aux_sym_2293.isTheta i).aux_lem_157) hQ).aux_ne_zero_lem_673 Y.cover.aux_sym_5808
      (Even.mul_right (by decide) q)
    (right_ne_zero_of_mul (hM ▸ M₀)) (dvd_mul_right _ _) hr F₀
  obtain ⟨b, hb⟩ := aux_eq_lem_2996 (m := 16 * k * aux_sym_608 g k) (q • l)
  obtain ⟨l', hl'⟩ := hb 0
  have hb : auxDef_12637 b = q • l + (16 * k * aux_sym_608 g k) • (-l') := by
    rw [zero_add b, show auxDef_12637 (0 : auxDef_13180 g k) = 0 by
      ext <;> simp [auxDef_12637], zero_add, natCast_zsmul] at hl'
    rw [hl', smul_neg, add_neg_cancel_right]
  have := zero _ (aux_eq_lem_3113 (Y := Y) k₀ hq hb ▸ h b (hq.elim fun v aux_sym_6589 =>
    ⟨l + (16 * v * aux_sym_608 g k) • (-l'), by
    rw [hb, smul_add, smul_smul]
    nth_rw 1 [aux_sym_6589]
    congr 2
    ring⟩))
  refine hl (Eq.trans ?_ this)
  have q₀ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Y.cover.ne_zero
  congr 2
  funext i
  rw [aux_sym_9165, show aux_sym_1429 (q • l) = q • aux_sym_1429 l from map_nsmul (auxDef_1591 g) q l,
    ← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, aux_decl_185, hM]
  congr 2
  push_cast
  field_simp

theorem AuxNs5881.AuxNs442.aux_lem_15993 {S} (h : c.AuxNs442 c' K q d S) (v : c.AuxNs91 K n)
    (dvd : q * q * (auxDef_4401 g q d).factorial ∣ k) (t : Y.AuxNs1323 e c) (t' : Y'.AuxNs1323 e c') :
    Y.AuxNs1349 Y' d ((fun p => (Y.cover.map (auxDef_4250 p.1),
      Y'.cover.map (auxDef_4250 p.2))) '' S) := by
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  obtain ⟨⟨o, ho, z₁, z₂⟩, double, aux_sym_940, ⟨aux_sym_7090, G, ⟨i₀, G₀⟩, hG⟩, -⟩ := h
  refine ⟨⟨o, ho, by simp [aux_eq_zero_lem_181, z₁, z₂]⟩, ?_, fun σ => ?_,
    aux_lem_33279 v.ne_zero dvd fun l hl => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨p', hp', u, w⟩ := double p hp
    exact ⟨p', hp', Prod.ext (aux_eq_lem_11839 v.ne_zero hq u)
      (aux_eq_lem_11839 v.ne_zero hq w)⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨s, hs⟩ := eq_of_ring_hom_complex_lem_22 e (K := K) (σ := σ.1) fun x hx => σ.2 _ ⟨x, hx, rfl⟩
    obtain ⟨p', hp', u, w⟩ := aux_sym_940 ⟨s.1, s.2⟩ p hp
    exact ⟨p', hp', Prod.ext (aux_eq_lem_10613 t hs u).symm (aux_eq_lem_10613 t' hs w).symm⟩
  · obtain ⟨l', hl'⟩ := aux_sym_7090 l hl
    exact ⟨_, ⟨_, hl', rfl⟩, rfl⟩
  choose Q hQ value using fun i => mvpoly_complex_eq_lem_16 fun μ => e (G i μ)
  have table (l i) :
    eval (Y.aux_sym_9165 (auxDef_4250 l)) (Q i) = e (∑ μ, G i μ * ∏ t, c.value (μ t) l) := by
    simp only [value, t.aux_sym_9165, map_sum, map_mul, map_prod]
  refine ⟨Q, hQ, ⟨i₀, ?_⟩, ?_⟩
  · rw [← aux_eq_zero_lem_181 z₁, table]
    simpa only [(v.zero _ z₁).1, map_ne_zero] using G₀
  rintro a a' ⟨p, hp, q⟩
  obtain ⟨κ, hκ⟩ := complex_iff_lem_5.1 (Prod.ext_iff.1 q).1.symm
  obtain ⟨κ', hκ'⟩ := complex_iff_lem_5.1 (Prod.ext_iff.1 q).2
  obtain ⟨u, hu⟩ := (aux_iff_lem_1584 (x := fun i => eval (Y.aux_sym_9165 (auxDef_4250 p.1)) (Q i))
    (Y'.aux_ne_zero_lem_1044 (auxDef_4250 p.2))).2 fun i j => by
      simp only [table, t'.aux_sym_9165, ← map_mul, hG p hp i j]
  refine ⟨κ ^ d * (u * κ'), fun i => ?_⟩
  rw [show Y.aux_sym_9165 a = _ from _root_.funext hκ, eval_of_mvpoly_lem_5 (hQ i), hu, hκ']
  ring

end AuxNs4304

end
