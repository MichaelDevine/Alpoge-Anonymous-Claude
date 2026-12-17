import Proofs.Matrix.MatrixSubalgebraFilter

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs3411
open Matrix NormedSpace AuxStruct26 aux_sym_6671.L aux_sym_6671.aux_sym_2962.AuxNs4467 Module
open W (aux_sym_816 aux_sym_1372 auxDef_2239 auxDef_194 aux_sym_11009 Pair aux_sym_8415 aux_sym_2678)
open aux_sym_10278 (aux_sym_8639 AuxStruct249)
open aux_sym_10278.A
open AuxNs502 (aux_sym_6806 aux_iff_lem_1028 finrank_eq_lem_48 aux_decl_292 aux_sym_8248 norm_exp_mem_of_subalgebra_lem aeval_mem_of_poly_subalgebra_lem)

section
variable {m m₀ : ℕ} {𝔅 : Subalgebra ℚ (aux_sym_5046 m₀ ℚ)} (κ : 𝔅 →ₐ[ℚ] aux_sym_5046 m ℚ) (a P : aux_sym_5046 m ℝ) {x : aux_sym_5046 m₀ ℝ} {y : aux_sym_5046 m ℝ}
theorem aux_sym_874 {n : ℕ} {y : aux_sym_5046 n ℝ} (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, y.map φ = 0) : y = 0 := AuxNs502.mem_of_matrix_submodule_lem_18 ⊥ fun φ => by rw [h φ]; exact map_zero (AuxNs502.aux_sym_7115 ℝ)
theorem aux_sym_299 {π : Matrix (Fin m) (Fin m₀) ℝ} {s : Matrix (Fin m₀) (Fin m) ℝ} {ε t g g' : aux_sym_5046 m ℝ} {t₀ g₀ g₀' : aux_sym_5046 m₀ ℝ} (aux_sym_6886 : π * s = ε)
    (aux_sym_3644 : s * ε = s) (c₁ : t * ε = ε * t) (c : t * π = π * t₀) (c₀ : t₀ * (s * π) = s * π * t₀) (a1 : s * g = g₀ * s)
    (a2 : g₀ * (1 - s * π) = 1 - s * π) (i : g * g' = 1) (i₀ : g₀' * g₀ = 1) : g₀ * t₀ * g₀' - t₀ = s * (g * t * g' - t) * π := by
  have st : s * t = t₀ * s := (show _ = s * (t * (π * s)) by rw [aux_sym_6886, c₁, ← Matrix.mul_assoc, aux_sym_3644]).trans (by
    rw [← Matrix.mul_assoc t, c, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← c₀, Matrix.mul_assoc, Matrix.mul_assoc, aux_sym_6886, aux_sym_3644])
  have aux_sym_8407 : g₀' * s = s * g' := (show _ = g₀' * (s * g * g') by rw [Matrix.mul_assoc s, i, Matrix.mul_one]).trans (by
    rw [a1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, i₀, Matrix.one_mul])
  have aux_sym_6691 : g₀' * (1 - s * π) = 1 - s * π := (congrArg (g₀' * ·) a2).symm.trans (by rw [← mul_assoc, i₀, one_mul])
  have aux_sym_5404 : t₀ * (1 - s * π) = (1 - s * π) * t₀ := by rw [mul_sub, sub_mul, c₀, mul_one, one_mul]
  have aux_sym_9087 : s * (g * t * g' - t) = (g₀ * t₀ * g₀' - t₀) * s := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc s, ← Matrix.mul_assoc s, a1, Matrix.mul_assoc g₀ s, st, Matrix.mul_assoc _ g₀', aux_sym_8407]
    simp only [Matrix.mul_assoc]
  rw [aux_sym_9087, Matrix.mul_assoc _ s, ← sub_eq_zero, ← mul_one_sub, sub_mul, mul_assoc, aux_sym_6691, mul_assoc, aux_sym_5404, ← mul_assoc, a2, sub_self]
def AuxStruct114 : Subalgebra ℝ (aux_sym_5046 m₀ ℝ × aux_sym_5046 m ℝ) := Algebra.adjoin ℝ (MonoidHom.mrange ((aux_sym_8297.comp 𝔅.val).prod (aux_sym_8297.comp κ)))
theorem aux_sym_4134 (b : 𝔅) : (aux_sym_1372 b.1, aux_sym_1372 (κ b)) ∈ AuxStruct114 κ := Algebra.subset_adjoin ⟨b, rfl⟩
variable {κ a P}
theorem linear_map_eq_lem_42 {w} (h : w ∈ AuxStruct114 κ) : ∀ φ : ℝ →ₗ[ℚ] ℚ, ∃ b : 𝔅, b.1 = w.1.map φ ∧ κ b = w.2.map φ := by
  replace h : w ∈ (AuxStruct114 κ).toSubmodule := h
  rw [AuxStruct114, Algebra.adjoin_eq_span, Submonoid.closure_eq] at h
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨b, rfl⟩ := h
    have : ∀ (φ : ℝ →ₗ[ℚ] ℚ) {n} (c : aux_sym_5046 n ℚ), φ 1 • c = (aux_sym_8297 c).map φ := fun φ _ c => Matrix.ext fun i j =>
      (mul_comm _ _).trans ((AuxNs502.pm φ 1 (c i j)).symm.trans (congrArg φ (mul_one _)))
    exact fun φ => ⟨φ 1 • b, this φ _, (map_smul κ _ b).trans (this φ _)⟩
  | zero => exact fun φ => ⟨0, (Matrix.map_zero _ φ.map_zero).symm, (map_zero κ).trans (Matrix.map_zero _ φ.map_zero).symm⟩
  | add _ _ _ _ u v => exact fun φ => let ⟨b, p, q⟩ := u φ; let ⟨b', p', q'⟩ := v φ
      ⟨b + b', (congrArg₂ (· + ·) p p').trans (Matrix.map_add _ φ.map_add _ _).symm,
        (map_add κ b b').trans ((congrArg₂ (· + ·) q q').trans (Matrix.map_add _ φ.map_add _ _).symm)⟩
  | smul c _ _ u => exact fun φ => u (φ ∘ₗ LinearMap.mulLeft ℚ c)
theorem aux_eq_zero_lem_2094 (h : (0, y) ∈ AuxStruct114 κ) : y = 0 := aux_sym_874 fun φ => let ⟨b, p, q⟩ := linear_map_eq_lem_42 h φ
  q.symm.trans ((congrArg κ (Subtype.ext (p.trans (Matrix.map_zero _ φ.map_zero)))).trans (map_zero κ))
theorem aux_lem_16028 {a₀ : aux_sym_5046 m₀ ℚ} {a : aux_sym_5046 m ℚ} (c₀ : ∀ b : 𝔅, b.1 * a₀ = a₀ * b.1) (c : ∀ b, κ b * a = a * κ b) (h : (x, y) ∈ AuxStruct114 κ) :
    Commute (aux_sym_1372 a₀) x ∧ Commute (aux_sym_1372 a) y := Prod.mk.inj (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (a := (aux_sym_1372 a₀, aux_sym_1372 a)) h (by
  rintro _ ⟨b, rfl⟩
  exact Prod.ext (Commute.map (c₀ b).symm aux_sym_8297) (Commute.map (c b).symm aux_sym_8297)))
variable (κ P) in
def aux_sym_1905 (c : ∀ w ∈ AuxStruct114 κ, Commute P w.2) : Subalgebra ℝ (aux_sym_5046 m₀ ℝ × aux_sym_5046 m ℝ) where
  carrier := {w | ∃ y, (w.1, y) ∈ AuxStruct114 κ ∧ P * w.2 = P * y}
  mul_mem' := fun ⟨y, p, q⟩ ⟨y', p', q'⟩ => ⟨y * y', mul_mem p p', by
    rw [Prod.snd_mul, ← mul_assoc, q, (c _ p).eq, mul_assoc, q', ← mul_assoc, ← (c _ p).eq, mul_assoc]⟩
  add_mem' := fun ⟨y, p, q⟩ ⟨y', p', q'⟩ => ⟨y + y', add_mem p p', by rw [Prod.snd_add, mul_add, mul_add, q, q']⟩
  algebraMap_mem' r := ⟨_, algebraMap_mem _ r, rfl⟩
theorem aux_lem_26503 {c y'} (h : (x, y) ∈ aux_sym_1905 κ P c) (h' : (x, y') ∈ aux_sym_1905 κ P c) : P * y = P * y' := by
  obtain ⟨w, p, q⟩ := sub_mem h h'
  rw [Prod.fst_sub, sub_self] at p
  rwa [aux_eq_zero_lem_2094 p, mul_zero, Prod.snd_sub, mul_sub, sub_eq_zero] at q
end

variable {D : AuxStruct54} {m : ℕ} {ρ : Fin D.n → aux_sym_5046 m ℚ} {ψ a : aux_sym_5046 m ℚ} {z : aux_sym_5046 m ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {e : Fin 2 → aux_sym_5046 m ℚ} {y : aux_sym_3583 D.n ℝ}
theorem aux_sym_138 {X q} (r : aux_sym_8586 ρ ψ a z y t e X q) {P f H : aux_sym_5046 m ℝ} (aux_sym_8069 : P ∈ Algebra.adjoin ℝ {aux_sym_1372 a}) (P0 : P ≠ 0) (cf : Commute (aux_sym_1372 a) f)
    (cH : H * aux_sym_1372 a = aux_sym_1372 a * H) (i : H⁻¹ * H = 1) (k : ∀ b, Commute (aux_sym_1372 a) b → ∃ c ∈ Algebra.adjoin ℝ {aux_sym_1372 a}, P * (f * b * f) = P * (c * f))
    {W : Submodule ℚ (aux_sym_3583 m ℚ)} (h : ∀ v ∈ W, (P * f) *ᵥ H⁻¹ *ᵥ aux_sym_8218 v = P *ᵥ H⁻¹ *ᵥ aux_sym_8218 v) : finrank ℚ W ≤ (minpoly ℚ a).natDegree := by
  obtain rfl | n := eq_or_ne W ⊥
  · exact (finrank_bot ℚ _).trans_le (Nat.zero_le _)
  obtain ⟨v, mv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt aux_sym_874 P0)
  have u := aux_sym_4696 r.pair.1.cm.2.2.2.1 (AuxNs502.mem_of_linear_map_lem φ aux_sym_8069) hφ
  have all := (aux_sym_6381 r.pair.1 r.pair.2.2 r.aux_sym_947 ((Subalgebra.centralizer ℚ {a}).toSubmodule.map ((mulVecBilin ℚ ℚ).flip v)) (by
      rintro _ ⟨b, c, rfl⟩
      exact ⟨a * b, Subalgebra.mul_mem _ (by rintro _ rfl; rfl) c, (mulVec_mulVec v a b).symm⟩) (by
      rintro j _ ⟨b, c, rfl⟩
      exact ⟨ρ j * b, Subalgebra.mul_mem _ (by rintro _ rfl; exact (r.pair.1.lie j j).2.2) c, (mulVec_mulVec v _ b).symm⟩)).resolve_left
    fun z => v0 ((one_mulVec v).symm.trans (z.le ⟨1, Subalgebra.one_mem _, rfl⟩))
  refine (Submodule.equivMapOfInjective (P.map φ).mulVecLin (mulVec_injective_of_isUnit u) W).finrank_eq.trans_le (AuxNs502.aux_le_lem_1743 (w := v) ?_)
  rintro _ ⟨w, aux_sym_4542, rfl⟩
  obtain ⟨b, aux_sym_3044, rfl⟩ := all.ge (Submodule.mem_top (x := w))
  have c' := aux_sym_7539 i cH
  have aux_sym_2063 : Commute (aux_sym_1372 a) (H⁻¹ * aux_sym_1372 b * H) := (Commute.mul_right c'.symm (Commute.map (aux_sym_3044 a rfl) aux_sym_8297)).mul_right cH.symm
  obtain ⟨c, aux_sym_9701, e⟩ := k _ aux_sym_2063
  have aux_sym_2167 : ∀ Y : aux_sym_5046 m ℝ, ∀ v, φ ∘ (Y *ᵥ aux_sym_8218 v) = Y.map φ *ᵥ v := fun Y v => funext fun j => by
    simp only [Function.comp, mulVec, dotProduct, map_sum, aux_sym_8218, mul_comm (Y _ _), AuxNs502.pm, map_apply, mul_comm (φ _)]
  refine ⟨(c * P).map φ, AuxNs502.mem_of_linear_map_lem φ (mul_mem aux_sym_9701 aux_sym_8069), (aux_sym_2167 _ v).symm.trans (Eq.trans (congrArg (φ ∘ ·) ?_) (aux_sym_2167 P _))⟩
  refine mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one _ i) ?_
  have h₁ := h v mv
  have h₂ := h _ aux_sym_4542
  change (P * f) *ᵥ H⁻¹ *ᵥ aux_sym_8218 (b *ᵥ v) = P *ᵥ H⁻¹ *ᵥ aux_sym_8218 (b *ᵥ v) at h₂
  change H⁻¹ *ᵥ _ = H⁻¹ *ᵥ P *ᵥ aux_sym_8218 (b *ᵥ v)
  rw [mulVec_mulVec, mulVec_mulVec, aux_sym_6257 c' aux_sym_8069, aux_sym_6257 c' (mul_mem aux_sym_9701 aux_sym_8069), ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← h₁, ← h₂,
    mulVec_mulVec _ c, ← mul_assoc, aux_sym_6257 (aux_sym_6257 rfl aux_sym_9701).symm aux_sym_8069, mul_assoc, ← e, ← mul_assoc, ← aux_sym_6257 (cf.mul_right aux_sym_2063).symm aux_sym_8069,
    mul_assoc, ← mulVec_mulVec, h₁, mulVec_mulVec _ _ P, aux_sym_6257 (cf.mul_right aux_sym_2063).symm aux_sym_8069, ← eq_of_matrix_lem_481]
  simp only [mulVec_mulVec, mul_assoc, mul_eq_one_comm.1 i, mul_one]; rfl

theorem aux_sym_3984 (pos : auxDef_2938) : polyDef_3 := fun D₀ m₀ ρ₀ h_step_36782 a₀ z₀ y₀ t₀ e₀ d => by
  obtain ⟨p, mp, p0, pp, η, aux_sym_5940, hη⟩ := aux_sym_363 d
  refine ⟨η, aux_sym_5940, fun D ι X t m ρ ψ a z e q aux_sym_10091 ex r ⟨κ, aux_sym_3262, _⟩ B T α l e' x hα ⟨_, _, h, aux_sym_442, aux_sym_3546⟩ => ?_⟩
  have q₀ := d.pair.1
  have q₁ := r.pair.1
  have k₀ := pos _ _ _ _ _ _ _ _ _ d
  have gc := fun {x y} => aux_lem_16028 (κ := κ) (x := x) (y := y) (fun b => (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (a := a₀) b.2 (by
    rintro _ (rfl | ⟨j, rfl⟩); exacts [rfl, (q₀.lie j j).2.2])).symm) fun b => (aux_sym_3262 b).1
  have on : ∀ x, Commute (aux_sym_1372 a₀) x → ∃ y, (x, y) ∈ AuxStruct114 κ := fun x c => by
    obtain ⟨w, u, rfl⟩ := Algebra.adjoin_le (S := (AuxStruct114 κ).map (AlgHom.fst ℝ _ _)) (by
      rintro _ ⟨b, u, rfl⟩; exact ⟨_, aux_sym_4134 κ ⟨b, Algebra.subset_adjoin u⟩, rfl⟩) (aux_sym_1773 q₀ k₀ d.aux_sym_947 c.symm)
    exact ⟨_, u⟩
  have aux_sym_1860 : ∀ c ∈ Algebra.adjoin ℝ {aux_sym_1372 a₀}, ∃ c' ∈ Algebra.adjoin ℝ {aux_sym_1372 a}, (c, c') ∈ AuxStruct114 κ := fun c u => by
    obtain ⟨Q, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℝ _).le u
    exact ⟨_, Algebra.adjoin_le (Set.singleton_subset_iff.2 (AuxNs502.aux_mem_lem_554 ((aux_sym_3262 ⟨a₀, Algebra.subset_adjoin (.inl rfl)⟩).2.2.2.2.2 rfl).1))
      (Polynomial.aeval_mem_adjoin_singleton ℝ _), aeval_mem_of_poly_subalgebra_lem (aux_sym_4134 κ ⟨a₀, Algebra.subset_adjoin (.inl rfl)⟩) Q⟩
  have ge : ∀ i, (aux_sym_1372 (e₀ i), aux_sym_1372 (e i)) ∈ AuxStruct114 κ := fun i => by
    obtain ⟨w, u⟩ := on _ (aux_sym_10896 q₀ i).symm
    obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    obtain ⟨b, v, -⟩ := linear_map_eq_lem_42 u φ
    have : b.1 = e₀ i := v.trans (Matrix.ext fun j k => LinearMap.congr_fun hφ (e₀ i j k))
    exact this ▸ (aux_sym_3262 b).2.2.2.1 i this ▸ aux_sym_4134 κ b
  have h_step_27627 : ∀ u, (aux_sym_248 ρ₀ u, aux_sym_248 ρ (aux_sym_4062 ι *ᵥ u)) ∈ AuxStruct114 κ := fun u => by
    rw [show aux_sym_248 ρ (aux_sym_4062 ι *ᵥ u) = _ from AuxNs502.sum_eq_of_matrix_lem_29 ρ (aux_sym_4062 ι) u, aux_sym_248, prod_mk_sum]
    exact sum_mem fun j _ => (AuxStruct114 κ).smul_mem (x := (_, _)) (by
      have := aux_sym_4134 κ ⟨ρ₀ j, Algebra.subset_adjoin (.inr ⟨j, rfl⟩)⟩
      rwa [(aux_sym_3262 _).2.2.1 j rfl, sum_eq_lem_835] at this) _
  obtain ⟨p', h_step_38612, gp⟩ := aux_sym_1860 p mp
  have h_step_16599 : p' * p' = p' := sub_eq_zero.1 (aux_eq_zero_lem_2094 (by simpa only [Prod.mk_mul_mk, Prod.mk_sub_mk, pp, sub_self] using sub_mem (mul_mem gp gp) gp))
  obtain ⟨ε, Y, pm, aux_sym_1612, hY, P0⟩ : ∃ ε Y, AuxNs51 D ε ∧ Y ∈ Algebra.adjoin ℝ {aux_sym_1372 a} ∧ (∀ u, aux_sym_248 ρ (ε *ᵥ u) = Y * aux_sym_248 ρ u) ∧ p' * Y ≠ 0 := by
    obtain ⟨n, ε, pm, s1, -⟩ := aux_lem_23334 D
    obtain ⟨-, -, -, ht⟩ := AuxNs502.hat (R := ℝ) q₁
    choose Y aux_sym_1612 hY using fun j => ht (ε j) (E.AuxNs2752.aux_sym_3892.2 fun x => ((pm j).1 x).symm)
    by_contra! z
    obtain ⟨B, hB⟩ := AuxNs502.aux_decl_558 q₁ r.pair.2.2 r.aux_sym_947 r.cut.1.1
    obtain rfl : p' = 0 := AuxNs502.aux_sym_8673 hB fun u => by
      rw [← one_mulVec u, ← s1, sum_mulVec, map_sum, Finset.mul_sum, zero_mul]
      exact Finset.sum_eq_zero fun j _ => by rw [hY j u, ← mul_assoc, z _ _ (pm j) (AuxNs502.aux_lem_10580 (aux_sym_1612 j)) (hY j), zero_mul]
    refine p0 (aux_sym_874 fun φ => by_contra fun n => ?_)
    obtain ⟨b, u, v⟩ := linear_map_eq_lem_42 gp φ
    refine r.pair.2.1 ?_
    obtain ⟨b', i⟩ := (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft ℚ b)).1 (fun _ _ h => Subtype.ext
      ((u ▸ aux_sym_4696 q₀.cm.2.2.2.1 (AuxNs502.mem_of_linear_map_lem φ mp) n).mul_left_cancel (congrArg Subtype.val h))) 1
    rw [← one_mul a, ← map_one κ, ← i, LinearMap.mulLeft_apply, map_mul, v, Matrix.map_zero _ φ.map_zero, zero_mul, zero_mul]
  obtain ⟨s, S⟩ := aux_sym_4787 aux_sym_10091 pm
  have aux_sym_8069 := mul_mem h_step_38612 aux_sym_1612
  let 𝓡 := aux_sym_1905 κ (p' * Y) fun w u => (aux_sym_6257 (gc u).2.symm aux_sym_8069).symm
  have le : ∀ {w}, w ∈ AuxStruct114 κ → w ∈ 𝓡 := fun u => ⟨_, u, rfl⟩
  have r1 : (p, 1) ∈ 𝓡 := ⟨p', gp, by rw [mul_one, mul_assoc, ← aux_sym_6257 (aux_sym_6257 rfl h_step_38612).symm aux_sym_1612, ← mul_assoc, h_step_16599]⟩
  have r2 : ∀ x, (aux_sym_248 ρ₀ (s *ᵥ x), aux_sym_248 ρ x) ∈ 𝓡 := fun x => ⟨_, h_step_27627 _, by
    rw [mul_assoc, mul_assoc, ← hY, ← hY, mulVec_mulVec, mulVec_mulVec, S.aux_sym_6886]⟩
  have all := aux_sym_294 (D := D) (P := fun g => ∃ g₀ ∈ aux_sym_11009 D₀, ∃ A₀ A, Lift ρ₀ h_step_36782 a₀ g₀ A₀ ∧ Lift ρ ψ a g A ∧ s * g = g₀ * s ∧
      g₀ * (1 - s * (ε * aux_sym_4062 ι)) = 1 - s * (ε * aux_sym_4062 ι) ∧ (A₀, A) ∈ 𝓡 ∧ (A₀⁻¹, A⁻¹) ∈ 𝓡)
    ⟨1, aux_mem_lem_1225, 1, 1, aux_lem_411, aux_lem_411, by simp, one_mul _, one_mem _, by rw [inv_one, inv_one]; exact one_mem _⟩
    fun g x ⟨g₀, m₀, A₀, A, u₀, u, a1, a2, a3, aux_sym_6438⟩ => ⟨_, aux_mem_lem_2090 (exp_mem_lem_11 _) m₀, _, _, aux_lem_264 (exp_lem_3 q₀ (s *ᵥ x)) u₀, aux_lem_264 (exp_lem_3 q₁ x) u,
      mul_mem (norm_exp_mem_of_subalgebra_lem (S := aux_sym_8248 s) (aux_eq_lem_7225 pm S x)) (show (g₀, g) ∈ aux_sym_8248 s from a1), by
      have := norm_exp_mem_of_subalgebra_lem (S := aux_sym_8248 (1 - s * (ε * aux_sym_4062 ι))) (x := ad D₀.L ℝ (s *ᵥ x)) (y := 0) (show _ = _ by rw [mul_zero, mul_sub, aux_eq_lem_7183 S, mul_one, sub_self])
      rw [mul_assoc, a2, ← show _ = exp _ * _ from this, exp_zero, mul_one], mul_mem (norm_exp_mem_of_subalgebra_lem (r2 x)) a3, by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.exp_neg, ← Matrix.exp_neg]; exact mul_mem aux_sym_6438 (norm_exp_mem_of_subalgebra_lem (neg_mem (r2 x)))⟩
  obtain ⟨H, uH⟩ := aux_lem_5195 q₁ h aux_sym_442
  have aux_sym_9945 := fun i => aux_mem_lem_2090 (aux_mem_lem_502 aux_sym_442) (hα i).1.2.1
  choose g₀ m₀ A₀ A u₀ u a1 a2 a3 aux_sym_6438 using fun i => all _ (aux_sym_9945 i)
  have rk := hη g₀ A₀ fun i => ⟨m₀ i, u₀ i, fun v => by
    have ce : ∀ {D : AuxStruct54} {ω} {t : aux_sym_5046 D.n ℚ}, aux_sym_9224 D ω → (∀ ω ∈ auxDef_2239 D, ω * t = t * ω) → aux_sym_1372 t * ω = ω * aux_sym_1372 t := fun c k =>
      (Submodule.span_le (p := (Subalgebra.centralizer ℝ {aux_sym_1372 _}).toSubmodule)).2 (by
        rintro _ ⟨ω, u, rfl⟩ _ rfl; exact Commute.map (k ω u).symm aux_sym_8297) (aux_sym_8584 c) _ rfl
    rw [aux_sym_299 S.aux_sym_6886 S.aux_sym_3644 (ce pm.1 (ex i).2) (by
      rw [← Matrix.mul_assoc, ce pm.1 (ex i).2, Matrix.mul_assoc, Matrix.mul_assoc]
      exact congrArg (HMul.hMul ε) ((aux_eq_lem_15563 (t i) ι).symm.trans ((congrArg aux_sym_4062 (ex i).1).trans (aux_eq_lem_15563 ι _)))) (ce S.pm.1 (q₀.inv i).2.2.1) (a1 i) (a2 i)
      (aux_decl_248 (aux_sym_9945 i)).1 (aux_decl_248 (m₀ i)).2]
    refine aux_sym_4092 pm S d.cut.aux_sym_10990.2.2.2 r.cut.2.1 aux_sym_5940.le (fun v => ?_) v
    rw [← aux_eq_lem_12078 aux_sym_442, mulVec_mulVec, mul_sub, mul_assoc h⁻¹, ← show aux_sym_1372 (l i) * aux_sym_1372 (α i) = aux_sym_1372 (α i) * aux_sym_1372 (t i) from
      (map_mul aux_sym_8297 _ _).symm.trans ((congrArg aux_sym_8297 (hα i).2.1).trans (map_mul aux_sym_8297 _ _)), Matrix.mul_inv_rev,
      nonsing_inv_nonsing_inv _ (aux_sym_2952 aux_sym_442).1.1]
    simpa only [← mul_assoc, (aux_decl_248 aux_sym_442).1, one_mul, mul_assoc _ (aux_sym_1372 (α i)), (aux_decl_248 (hα i).1.2.1).1, mul_one] using aux_sym_3546 i v⟩
  clear hη aux_sym_3546 all ex aux_sym_10091 aux_sym_3262
  have aux_sym_9789 := fun i => (((show Commute _ _ from (u₀ i).2.1).mul_left (aux_sym_10896 q₀ i)).mul_left (aux_lem_32772 q₀ (m₀ i) (u₀ i)).2.1).symm
  have aux_sym_3392 := fun i => mul_mem (mul_mem (a3 i) (le (ge i))) (aux_sym_6438 i)
  have aux_sym_2954 : ∀ i, A i * aux_sym_1372 (e i) * (A i)⁻¹ * H⁻¹ = H⁻¹ * aux_sym_1372 (e' i) := fun i => by
    obtain ⟨C, aux_sym_3191, c⟩ := (hα i).2.2
    have v := aux_lem_264 (aux_lem_32772 q₁ (aux_sym_9945 i) (u i)) (aux_lem_264 (aux_lem_32772 q₁ aux_sym_442 uH) aux_sym_3191)
    rw [(aux_decl_248 (aux_sym_9945 i)).2] at v
    have := aux_sym_6257 (aux_sym_10896 q₁ i) (aux_mem_lem_1234 r.aux_sym_947 v.2.1 fun x => by rw [v.2.2, one_mulVec])
    refine (IsUnit.of_mul_eq_one _ (aux_lem_29857 q₁ aux_sym_3191).2.1).mul_right_cancel ?_
    simp only [mul_assoc] at this ⊢
    rw [this, c, ← mul_assoc, (aux_lem_29857 q₁ (u i)).2.1, one_mul]
  obtain ⟨y₁, y₂, f, c₁, c₂, c₃, e₁, k⟩ := aux_eq_lem_9857 (Q := aux_sym_1372 h_step_36782 * aux_sym_10634 ρ₀ z₀ y₀) (a := aux_sym_1372 a₀) k₀ (by
      rw [← mul_assoc, aux_eq_lem_3069 q₀, neg_mul, mul_assoc, (aux_lem_6290 q₀ (.refl _) (aux_lem_7826 q₀ y₀).symm).eq, mul_assoc])
    ((aux_sym_4696 q₀.cm.2.2.2.1 (Algebra.self_mem_adjoin_singleton _ _) d.pair.2).map aux_sym_8297) (aux_sym_9789 1) ((aux_sym_9789 0).mul_right (aux_sym_6257 rfl mp)) (by
      rw [mul_assoc, ← mul_assoc p, ← aux_sym_6257 (aux_sym_9789 0).symm mp, mul_assoc _ p, pp, ← mul_assoc, aux_sym_8941 q₀ (u₀ 0)]) rk
  obtain ⟨w₁, g₁⟩ := on _ c₁
  obtain ⟨w₂, g₂⟩ := on _ c₂
  obtain ⟨f', g₃⟩ := on _ c₃
  have e₂ := aux_lem_26503 (y' := 1) (e₁ ▸ add_mem (add_mem (mul_mem (le g₁) (aux_sym_3392 1)) (mul_mem (le g₂) (sub_mem (one_mem _) (mul_mem (aux_sym_3392 0) r1)))) (le g₃) :
    (1, w₁ * (A 1 * aux_sym_1372 (e 1) * (A 1)⁻¹) + w₂ * (1 - A 0 * aux_sym_1372 (e 0) * (A 0)⁻¹ * 1) + f') ∈ 𝓡) (one_mem 𝓡)
  have h_step_27446 := aux_lem_29857 q₁ uH
  clear aux_sym_3392 aux_sym_9789 rk a1 a2 a3 aux_sym_6438 u₀ m₀ ge h_step_27627 hα on S pos d k₀ e₁ g₁ g₂ c₁ c₂ c₃ hY r1 gp pm aux_sym_9945
  rw [finrank_eq_lem_48 (e' 1) (e' 0)]
  refine Nat.add_le_add_left (aux_sym_138 r aux_sym_8069 P0 (gc g₃).2 uH.2.1 h_step_27446.1 (fun b aux_sym_3044 => ?_) fun v mv => ?_) _
  · let 𝓜 : Submonoid (aux_sym_5046 m ℝ) := ⟨⟨{b | ∃ c ∈ Algebra.adjoin ℝ {aux_sym_1372 a}, ∃ x y, (x, y) ∈ 𝓡 ∧ Commute y (aux_sym_1372 a) ∧ b = c * y},
      fun ⟨c, u, x, y, v, w, e⟩ ⟨c', u', x', y', v', w', e'⟩ => ⟨_, mul_mem u u', _, _, mul_mem v v', w.mul_left w', by
        rw [e, e', mul_assoc, ← mul_assoc y, aux_sym_6257 w u', mul_assoc, mul_assoc]; rfl⟩⟩, 1, one_mem _, 1, 1, one_mem _, .one_left _, (one_mul 1).symm⟩
    have : b ∈ (Algebra.adjoin ℝ _).toSubmodule := aux_sym_1773 q₁ r.pair.2.2 r.aux_sym_947 aux_sym_3044.symm
    rw [Algebra.adjoin_eq_span] at this
    refine (Submodule.span_le (p := ((Algebra.adjoin ℝ {aux_sym_1372 a}).toSubmodule.map (LinearMap.mulLeft ℝ (p' * Y) ∘ₗ LinearMap.mulRight ℝ f')).comap
      (LinearMap.mulLeft ℝ (p' * Y) ∘ₗ LinearMap.mulRight ℝ f' ∘ₗ LinearMap.mulLeft ℝ f'))).2 (fun b u => ?_) this |>.imp fun _ h => ⟨h.1, h.2.symm⟩
    obtain ⟨c, aux_sym_9701, x, y, v, -, rfl⟩ := (Submonoid.closure_le (S := 𝓜)).2 (by
      rintro _ ⟨_, rfl | ⟨j, rfl⟩, rfl⟩
      exacts [⟨_, Algebra.self_mem_adjoin_singleton _ _, 1, 1, one_mem _, .one_left _, (mul_one _).symm⟩,
        ⟨1, one_mem _, _, _, r2 _, aux_lem_7826 q₁ _, ((one_mul _).trans (aux_eq_lem_2489 j)).symm⟩]) u
    obtain ⟨c₀, m₀, e₃⟩ := k x (let ⟨_, w, _⟩ := v; (gc w).1)
    obtain ⟨c', m', w⟩ := aux_sym_1860 c₀ m₀
    have := aux_lem_26503 (y' := c' * f') (e₃ ▸ mul_mem (mul_mem (le g₃) v) (le g₃) : (c₀ * f, f' * y * f') ∈ 𝓡) (mul_mem (le w) (le g₃))
    have aux_sym_6792 := aux_sym_6257 (aux_sym_6257 rfl aux_sym_8069).symm aux_sym_9701
    refine ⟨c * c', Subalgebra.mul_mem _ aux_sym_9701 m', show _ * (c * c' * f') = _ * (f' * (c * y) * f') from ?_⟩
    rw [← mul_assoc f', aux_sym_6257 (gc g₃).2.symm aux_sym_9701, mul_assoc c, mul_assoc c, mul_assoc c, ← mul_assoc _ c, ← mul_assoc _ c, aux_sym_6792, mul_assoc c,
      mul_assoc c, this]
  obtain ⟨v0, v1⟩ := (aux_iff_lem_1028 (aux_injective_lem_332 ((map_mul aux_sym_8297 _ _).trans ((IsUnit.of_mul_eq_one _ h_step_27446.1).mul_left_cancel (by
    rw [← mul_assoc, ← aux_eq_lem_6269, ← aux_sym_2954, mul_assoc, ← aux_sym_2954, ← mul_assoc, aux_sym_8941 q₁ (u 0)]))))).1 mv
  have ev : ∀ i, (A i * aux_sym_1372 (e i) * (A i)⁻¹) *ᵥ H⁻¹ *ᵥ aux_sym_8218 v = H⁻¹ *ᵥ aux_sym_8218 (e' i *ᵥ v) := fun i => by
    rw [mulVec_mulVec, aux_sym_2954, ← mulVec_mulVec, ← eq_of_matrix_lem_481]; rfl
  have := congrArg (· *ᵥ H⁻¹ *ᵥ aux_sym_8218 v) e₂
  simp only [mul_one, ← mulVec_mulVec _ (p' * Y), add_mulVec, ← mulVec_mulVec _ w₁, ← mulVec_mulVec _ w₂, sub_mulVec, one_mulVec, ev, v0, v1,
    sub_self, show aux_sym_8218 (0 : aux_sym_3583 m ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero, zero_add] at this
  exact (mulVec_mulVec _ _ f').symm.trans this

end aux_sym_6671.aux_sym_6529.AuxNs3411
