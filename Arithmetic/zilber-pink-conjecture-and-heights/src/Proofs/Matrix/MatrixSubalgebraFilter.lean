import Proofs.Polynomial.PolyMatrixTraceMem
import Proofs.Matrix.MatrixDetTrace58
import Proofs.Matrix.MatrixTraceSubmodule22

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs3411
open Matrix NormedSpace Filter Topology AuxStruct26 aux_sym_6671.L aux_sym_6671.aux_sym_2962.AuxNs4467
open W (aux_sym_816 aux_sym_1372 auxDef_2239 auxDef_194 aux_sym_11009 Pair aux_sym_8415 aux_sym_2678)
open aux_sym_10278 (aux_sym_8639 AuxStruct249)
open aux_sym_10278.A
variable {D D₀ : AuxStruct54} {m : ℕ} {ρ : Fin D.n → aux_sym_5046 m ℚ} {ψ a : aux_sym_5046 m ℚ} {z A A' Y : aux_sym_5046 m ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {e : Fin 2 → aux_sym_5046 m ℚ}
  {g g' : aux_sym_5046 D.n ℝ} {y : aux_sym_3583 D.n ℝ}

theorem continuous_exp_lem : Continuous (exp : aux_sym_5046 m ℝ → aux_sym_5046 m ℝ) := by open scoped Matrix.Norms.Operator in exact exp_continuous
theorem aux_decl_248 (h : g ∈ aux_sym_11009 D) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 := ⟨mul_nonsing_inv _ (aux_sym_2952 h).1.1, nonsing_inv_mul _ (aux_sym_2952 h).1.1⟩
theorem aux_sym_294 {P : aux_sym_5046 D.n ℝ → Prop} (o : P 1) (k : ∀ g x, P g → P (exp (ad D.L ℝ x) * g)) : ∀ g ∈ aux_sym_11009 D, P g :=
  aux_lem_12049 isPreconnected_connectedComponentIn subset_rfl aux_mem_lem_1225 univ_mem (fun g _ x _ _ => ⟨k g x, fun u => by
    simpa only [← mul_assoc, aux_eq_lem_14178, mul_eq_one_comm.1 (exp_eq_lem_88 (ad D.L ℝ x)), one_mul] using k _ (-x) u⟩) o
theorem aux_sym_7539 {n : ℕ} {A B C : aux_sym_5046 n ℝ} (i : A⁻¹ * A = 1) (h : A * B = C * A) : A⁻¹ * C = B * A⁻¹ := by
  rw [← mul_one (_ * C), ← mul_eq_one_comm.1 i, mul_assoc, ← mul_assoc C, ← h, ← mul_assoc, ← mul_assoc, i, one_mul]
theorem aux_sym_5442 {U E : Fin 2 → aux_sym_5046 m ℝ} {p : aux_sym_5046 m ℝ} (i : ∀ j, (U j)⁻¹ * U j = 1) (c : U 0 * p = p * U 0) :
    (U 0 * E 0 * (U 0)⁻¹ * p).rank = (E 0 * p).rank ∧
      (U 1 * E 1 * (U 1)⁻¹ * (U 0 * E 0 * (U 0)⁻¹ * p)).rank = (E 1 * (U 1)⁻¹ * U 0 * E 0 * p).rank := by
  have l := fun B : aux_sym_5046 m ℝ => rank_mul_eq_left_of_isUnit_det _ B (isUnit_det_of_right_inverse (i 0))
  have r := fun j (B : aux_sym_5046 m ℝ) => rank_mul_eq_right_of_isUnit_det _ B (isUnit_det_of_left_inverse (i j))
  rw [mul_assoc _ _ p, aux_sym_7539 (i 0) c, ← mul_assoc, ← mul_assoc, l, l]
  simp only [mul_assoc, r, and_self]
variable (ρ a Y) in
def aux_sym_1100 (t : aux_sym_5046 D.n ℚ) : Prop := Commute Y (aux_sym_1372 a) ∧ ∀ x, aux_sym_1372 t *ᵥ x = x → Commute Y (aux_sym_248 ρ x)
theorem aux_sym_1100.aux_sym_4629 {t} (h : aux_sym_1100 ρ a Y t) (u : Lift ρ ψ a g A) (u' : Lift ρ ψ a g' A') (i : g * g' = 1) (c : g' * aux_sym_1372 t = aux_sym_1372 t * g') :
    aux_sym_1100 ρ a (A * Y * A') t := ⟨(Commute.mul_left u.2.1 h.1).mul_left u'.2.1, fun x f => show _ = _ by
  rw [mul_assoc, u'.2.2, ← mul_assoc, mul_assoc A, (h.2 _ (by rw [mulVec_mulVec, ← c, ← mulVec_mulVec, f])).eq, ← mul_assoc, u.2.2,
    mulVec_mulVec, i, one_mulVec, mul_assoc, mul_assoc, mul_assoc]⟩
section
variable (p : Pair D m ρ ψ a z t e)
include p
theorem aux_lem_32772 (h : g ∈ aux_sym_11009 D) (u : Lift ρ ψ a g A) : Lift ρ ψ a g⁻¹ A⁻¹ := have i := aux_lem_29857 p u
  ⟨by rw [← congrArg (A⁻¹ᵀ * · * A⁻¹) u.1, mul_assoc, mul_assoc, i.2.1, mul_one, ← mul_assoc, ← transpose_mul, i.2.1, transpose_one, one_mul],
    aux_sym_7539 i.1 u.2.1, fun x => aux_sym_7539 i.1 (by rw [u.2.2, mulVec_mulVec, (aux_decl_248 h).1, one_mulVec])⟩
theorem aux_sym_10896 (i) : Commute (aux_sym_1372 (e i)) (aux_sym_1372 a) := Commute.map (p.inv i).2.2.2.2.2.1.symm aux_sym_8297
theorem aux_sym_2758 (i) : aux_sym_1372 (e i) * aux_sym_1372 (e i) = aux_sym_1372 (e i) := (map_mul aux_sym_8297 _ _).symm.trans (congrArg aux_sym_8297 (p.inv i).2.2.2.1)
theorem aux_decl_268 (i) : aux_sym_1372 (t i) * aux_sym_1372 (t i) = 1 := (map_mul aux_sym_8297 _ _).symm.trans ((congrArg aux_sym_8297 (p.inv i).2.1).trans (map_one aux_sym_8297))
theorem aux_sym_8941 (u : Lift ρ ψ a g A) (i) : A * aux_sym_1372 (e i) * A⁻¹ * (A * aux_sym_1372 (e i) * A⁻¹) = A * aux_sym_1372 (e i) * A⁻¹ := by
  rw [mul_assoc, mul_assoc A _ A⁻¹, ← mul_assoc A⁻¹, (aux_lem_29857 p u).1, one_mul, mul_assoc, ← mul_assoc (aux_sym_1372 _), aux_sym_2758 p]
end
theorem aux_sym_363 (d : AuxStruct249 ρ ψ a y z t e) : ∃ p ∈ Algebra.adjoin ℝ {aux_sym_1372 a}, p ≠ 0 ∧ p * p = p ∧ ∃ η > 0, ∀ (g : Fin 2 → _) (A : Fin 2 → aux_sym_5046 m ℝ),
    (∀ i, g i ∈ aux_sym_11009 D ∧ Lift ρ ψ a (g i) (A i) ∧ ∀ u, aux_sym_8639 D y ((g i * aux_sym_1372 (t i) * (g i)⁻¹ - aux_sym_1372 (t i)) *ᵥ u) ≤ η * aux_sym_8639 D y u) →
    (A 0 * aux_sym_1372 (e 0) * (A 0)⁻¹ * p).rank ≤ (A 1 * aux_sym_1372 (e 1) * (A 1)⁻¹ * (A 0 * aux_sym_1372 (e 0) * (A 0)⁻¹ * p)).rank + 2 := by
  obtain ⟨p, mp, p0, pp, gen⟩ := d.gen
  have q := d.pair.1
  let 𝓔 : Fin 2 → Set (aux_sym_5046 m ℝ) := fun i => {E | ∃ c C, c ∈ aux_sym_11009 D ∧ c * aux_sym_1372 (t i) = aux_sym_1372 (t i) * c ∧ Lift ρ ψ a c C ∧ E = C * aux_sym_1372 (e i) * C⁻¹}
  have aux_sym_4494 : ∀ i, (𝓔 i).Finite := fun i => aux_lem_22863 (by rintro _ ⟨c, C, -, -, u, rfl⟩; exact aux_sym_8941 q u i) (by
    rintro _ ⟨c, C, h, k, u, rfl⟩ _ ⟨c', C', h', k', u', rfl⟩
    have z := ((show aux_sym_1100 ρ a (aux_sym_1372 (e i)) (t i) from ⟨aux_sym_10896 q i, fun x f => ((AuxNs502.aux_iff_lem_1914 (R := ℝ) q i x).1 f).symm⟩).aux_sym_4629 u' (aux_lem_32772 q h' u') (aux_decl_248 h').1
      (aux_sym_7539 (aux_decl_248 h').2 k')).aux_sym_4629 (aux_lem_32772 q h u) u (aux_decl_248 h).2 k
    generalize C' * aux_sym_1372 (e i) * C'⁻¹ = Y at z
    have : aux_sym_1372 (e i) * _ = _ * aux_sym_1372 (e i) := mem_of_submodule_lem_122 (W := (Subalgebra.centralizer ℝ {aux_sym_1372 (e i)}).toSubmodule)
      (S := (fun b => (b, b)) '' insert a {b | ∃ x, t i *ᵥ x = x ∧ b = ∑ k, x k • ρ k}) (fun c h => by
        rintro _ rfl
        exact Commute.map (d.aux_sym_5619 i c (h _ ⟨a, .inl rfl, rfl⟩) fun x f => h _ ⟨_, .inr ⟨x, f, rfl⟩, rfl⟩).symm aux_sym_8297) (x := C⁻¹ * Y * C) (by
        rintro _ ⟨_, rfl | ⟨x, f, rfl⟩, rfl⟩
        exacts [z.1, show _ * aux_sym_1372 _ = aux_sym_1372 _ * _ from sum_eq_lem_835 (ρ := ρ) x ▸ z.2 _ ((eq_of_matrix_lem_481 _ x).trans (congrArg aux_sym_8218 f))]) _ rfl
    simpa only [mul_assoc, (aux_lem_29857 q u).2.1, mul_one, ← mul_assoc C C⁻¹, one_mul] using congrArg (C * · * C⁻¹) this)
  have c := (aux_sym_3178 ρ).continuous_of_finiteDimensional
  obtain ⟨h_step_47882, h₀, O₁, h₁, hO⟩ := mem_nhds_prod_iff.1 ((eventually_all_finite (aux_sym_4494 0)).2 fun E₀ _ => (eventually_all_finite (aux_sym_4494 1)).2 fun E₁ _ =>
    ((show Continuous fun x : aux_sym_3583 D.n ℝ × aux_sym_3583 D.n ℝ => E₁ * exp (-aux_sym_3178 ρ x.2) * exp (aux_sym_3178 ρ x.1) * E₀ * p from (((continuous_const.mul
      (continuous_exp_lem.comp (c.comp continuous_snd).neg)).mul (continuous_exp_lem.comp (c.comp continuous_fst))).mul continuous_const).mul continuous_const).tendsto'
        (0, 0) (E₁ * (E₀ * p)) (by simp [mul_assoc])).eventually (aux_sym_2982 _))
  have aux_sym_5026 : ∀ i, aux_sym_10665.aux_sym_4497 D (aux_sym_1372 (t i)) := fun i =>
    ⟨⟨isUnit_det_of_right_inverse (aux_decl_268 q i), aux_eq_lem_6556 (q.inv i).1.2.2⟩, (q.inv i).1.2.2.2⟩
  choose η aux_sym_5940 hη using fun i => aux_sym_3427 (aux_sym_122.aux_lem_24295 d.cut.aux_sym_10990.2.2.2) (aux_sym_4583 (aux_sym_5026 i) (aux_decl_268 q i) (aux_sym_3679 (inter_mem h₀ h₁)))
  refine ⟨p, mp, p0, pp, min (η 0) (η 1), lt_min (aux_sym_5940 0) (aux_sym_5940 1), fun g A h => ?_⟩
  have : ∀ i, ∃ x ∈ h_step_47882 ∩ O₁, ∃ c C, c ∈ aux_sym_11009 D ∧ c * aux_sym_1372 (t i) = aux_sym_1372 (t i) * c ∧ Lift ρ ψ a c C ∧ A i = exp (aux_sym_248 ρ x) * C := fun i => by
    obtain ⟨m, l, k⟩ := h i
    have s : g i * aux_sym_1372 (t i) * (g i)⁻¹ * (g i * aux_sym_1372 (t i) * (g i)⁻¹) = 1 := by
      rw [mul_assoc, mul_assoc (g i) _ _⁻¹, ← mul_assoc _⁻¹, (aux_decl_248 m).2, one_mul, mul_assoc, ← mul_assoc (aux_sym_1372 _), aux_decl_268 q, one_mul, (aux_decl_248 m).1]
    obtain ⟨u, ⟨mu, o⟩, e⟩ := hη i _ (fun u => (k u).trans (mul_le_mul_of_nonneg_right (by fin_cases i <;> simp) (aux_sym_7990.aux_le_lem_9115 d.cut.aux_sym_10990.2.2.2 u)))
      ⟨isUnit_det_of_right_inverse s, aux_sym_10576.mul (aux_sym_10576.mul (aux_sym_2952 m).1.2 (aux_sym_5026 i).1.2) (aux_sym_2952 (aux_mem_lem_502 m)).1.2⟩ s
    obtain ⟨x, o', rfl⟩ := o (aux_sym_2952 mu).1
    exact ⟨x, o', _, _, aux_mem_lem_2090 (aux_mem_lem_502 mu) m, by
      rw [← mul_assoc, ← aux_sym_7539 (aux_decl_248 mu).2 e.symm, mul_assoc, mul_assoc, mul_assoc, (aux_decl_248 m).2, mul_one], aux_lem_264 (aux_lem_32772 q mu (exp_lem_3 q x)) l, by
      rw [← mul_assoc, (aux_lem_29857 q (exp_lem_3 q x)).2.1, one_mul]⟩
  choose x o c C aux_sym_9701 k u e₁ using this
  have r₁ := aux_sym_5442 (E := fun i => aux_sym_1372 (e i)) (fun i => (aux_lem_29857 q (u i)).1) (aux_sym_6257 (u 0).2.1 mp)
  have r₂ := aux_sym_5442 (E := fun i => C i * aux_sym_1372 (e i) * (C i)⁻¹) (fun i => (aux_lem_29857 q (exp_lem_3 q (x i))).1) (aux_sym_6257 (exp_lem_3 q (x 0)).2.1 mp)
  have r₃ := gen c C fun i => ⟨aux_sym_9701 i, k i, .of_mul_eq_one _ (aux_lem_29857 q (u i)).2.1, (u i).2.1, fun j => by
    rw [← aux_eq_lem_2489, (u i).2.2, mulVec_single_one]; rfl⟩
  have r₄ := hO (Set.mk_mem_prod (o 0).1 (o 1).2) _ ⟨_, _, aux_sym_9701 0, k 0, u 0, rfl⟩ _ ⟨_, _, aux_sym_9701 1, k 1, u 1, rfl⟩
  simp only [e₁, Matrix.mul_inv_rev, Matrix.exp_neg, ← aux_eq_lem_11820, mul_assoc] at r₁ r₂ r₃ r₄ ⊢
  omega

theorem aux_eq_lem_12078 (h : g ∈ aux_sym_11009 D) (w) : aux_sym_8639 D (g *ᵥ y) (g *ᵥ w) = aux_sym_8639 D y w := by
  rw [aux_sym_8639, aux_sym_10665.P.aux_eq_lem_12043 (aux_sym_2952 h).1, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, mul_assoc,
    (aux_decl_248 h).2, mul_one, one_mulVec, aux_sym_8639]
theorem aux_sym_5344 {n n' : ℕ} {L : MatrixSumStruct n} {L' : MatrixSumStruct n'} {π : Matrix (Fin n) (Fin n') ℝ} {y y'} (h : ad L ℝ y * π = π * ad L' ℝ y') :
    aux_sym_2332 L y * π = π * aux_sym_2332 L' y' := by
  simp only [aux_sym_2332, pow_two, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
theorem aux_le_lem_6868 (hy : y ∈ D.X) (c : aux_sym_9224 D g) (i : g * g = g) (w) : aux_sym_8639 D y (g *ᵥ w) ≤ aux_sym_8639 D y w := by
  have k : ∀ {f}, aux_sym_9224 D f → f * f = f → aux_sym_8639 D y (f *ᵥ w) = w ⬝ᵥ D.aux_sym_6532 y *ᵥ f *ᵥ w := fun c i => by
    rw [aux_sym_8639, aux_sym_122.aux_lem_31129, aux_sym_122.aux_lem_31129, mulVec_mulVec w, aux_sym_5344 (c y), ← mulVec_mulVec, trace_eq_lem_82, trace_eq_lem_82, c.ad, c.ad, ← c w, mul_assoc,
      ← mul_assoc _ _ (ad _ _ _), i]
  have := aux_sym_7990.aux_le_lem_9115 hy ((1 - g) *ᵥ w)
  rw [k (fun x => by rw [mul_sub, sub_mul, c x, mul_one, one_mul]) (by simp [mul_sub, sub_mul, i]), sub_mulVec, one_mulVec, mulVec_sub,
    dotProduct_sub, ← k c i] at this
  exact sub_nonneg.1 this
variable {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {s : Matrix (Fin D₀.n) (Fin D.n) ℝ} (c : AuxNs51 D g) (S : Sc D₀ D (g * aux_sym_4062 ι) g s)
include S
theorem aux_sym_98 : s * (g * aux_sym_4062 ι) * s = s := by rw [Matrix.mul_assoc, S.aux_sym_6886, S.aux_sym_3644]
theorem aux_eq_lem_7183 (x) : ad D₀.L ℝ (s *ᵥ x) * (s * (g * aux_sym_4062 ι)) = ad D₀.L ℝ (s *ᵥ x) := by rw [S.pm.1, ← S.pm.1.ad, mulVec_mulVec, aux_sym_98 S]
include c
theorem aux_eq_lem_7225 (x) : s * ad D.L ℝ x = ad D₀.L ℝ (s *ᵥ x) * s := by
  rw [← aux_eq_lem_7183 S, S.pm.1, Matrix.mul_assoc s, Matrix.mul_assoc s, ← S.ad, mulVec_mulVec, S.aux_sym_6886, c.1.ad, ← Matrix.mul_assoc, S.aux_sym_3644]
theorem aux_eq_lem_9088 (y u) : aux_sym_8639 D (aux_sym_816 ι y) ((g * aux_sym_4062 ι) *ᵥ u) = aux_sym_8639 D₀ y ((s * (g * aux_sym_4062 ι)) *ᵥ u) := by
  have : ad D.L ℝ (aux_sym_816 ι y) * (g * aux_sym_4062 ι) = g * aux_sym_4062 ι * ad D₀.L ℝ y := by
    rw [← S.aux_sym_2, ← Matrix.mul_assoc, c.1, ← c.1.ad, show g *ᵥ aux_sym_816 ι y = _ from mulVec_mulVec y g (aux_sym_4062 ι), S.ad, Matrix.mul_assoc,
      Matrix.mul_assoc _ (ad _ _ _), S.pm.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc _ s, S.aux_sym_6886]
  rw [aux_sym_8639, aux_sym_8639, aux_sym_122.aux_lem_31129, aux_sym_122.aux_lem_31129, mulVec_mulVec u (aux_sym_2332 _ _), mulVec_mulVec u (aux_sym_2332 _ _), aux_sym_5344 this, aux_sym_5344 (S.pm.1 y), ← mulVec_mulVec u _ (aux_sym_2332 _ _),
    ← mulVec_mulVec u _ (aux_sym_2332 _ _),
    trace_eq_lem_82, trace_eq_lem_82, S.ad, S.ad, S.pm.1.ad, S.pm.1.ad, ← Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]
theorem aux_sym_4092 {y} (h : y ∈ D₀.X) (h' : aux_sym_816 ι y ∈ D.X) {B : aux_sym_5046 D.n ℝ} {η : ℝ} (aux_sym_5940 : 0 ≤ η) (k : ∀ v, aux_sym_8639 D (aux_sym_816 ι y) (B *ᵥ v) ≤ η * aux_sym_8639 D (aux_sym_816 ι y) v)
    (u) : aux_sym_8639 D₀ y ((s * B * (g * aux_sym_4062 ι)) *ᵥ u) ≤ η * aux_sym_8639 D₀ y u := by
  rw [← mulVec_mulVec, ← mulVec_mulVec _ s, ← aux_sym_98 S, ← mulVec_mulVec _ _ s, ← aux_eq_lem_9088 c S, mulVec_mulVec _ _ s, S.aux_sym_6886]
  exact ((aux_le_lem_6868 h' c.1 c.2.1 _).trans (k _)).trans (mul_le_mul_of_nonneg_left (aux_eq_lem_9088 c S y u ▸ aux_le_lem_6868 h S.pm.1 S.pm.2.1 u) aux_sym_5940)

end aux_sym_6671.aux_sym_6529.AuxNs3411
