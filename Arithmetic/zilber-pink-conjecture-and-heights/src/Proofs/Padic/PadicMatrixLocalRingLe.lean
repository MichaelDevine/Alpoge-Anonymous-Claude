import Proofs.Padic.PadicMatrixDet
import Proofs.Matrix.MatrixRingHomSubgroup5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.B
open Matrix AuxStruct54 K
open aux_sym_7836 (AuxNs34 aux_sym_3395)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open aux_sym_9078 (aux_sym_5591)
variable {D : AuxStruct54} {p d M N m : ℕ} {a b k t t' κ γ η : aux_sym_5046 D.n (aux_sym_1633 p)} {q : auxDef_9580 p}

theorem aux_lem_314 (h : m ≠ 0) : ∀ x : aux_sym_1633 p, (∀ q, ‖x q‖ ≤ 1) → ∃ z : ℤ, ∀ q : auxDef_9580 p, ‖(z : ℚ_[q.1.1]) - x q‖ ≤ ‖(m : ℚ_[q.1.1])‖ := by
  have i : ∀ (z : ℤ) (x : aux_sym_1633 p) (q : auxDef_9580 p), ‖x q‖ ≤ 1 → ‖(z : ℚ_[q.1.1]) - x q‖ ≤ 1 := fun z x q h => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsUltrametricDist.norm_intCast_le_one _ _) ((norm_neg _).trans_le h))
  induction m using induction_on_primes with
  | zero => exact (h rfl).elim
  | one => exact fun x h => ⟨0, fun q => (i 0 x q (h q)).trans_eq (by rw [Nat.cast_one, norm_one])⟩
  | prime_mul l m hl ih =>
    intro x hx
    have o := fun q : auxDef_9580 p => aux_sym_3122 q (Nat.pos_of_ne_zero (right_ne_zero_of_mul h))
    obtain ⟨z, hz⟩ := ih (right_ne_zero_of_mul h) x hx
    obtain ⟨y, hy, aux_sym_2778⟩ : ∃ y : aux_sym_1633 p, (∀ q, x q = z + m * y q) ∧ ∀ q, ‖y q‖ ≤ 1 := ⟨fun q => (x q - z) / m, fun q => by
      rw [mul_div_cancel₀ _ (norm_pos_iff.1 (o q)), add_sub_cancel], fun q => by
      rw [norm_div, div_le_one (o q), norm_sub_rev]; exact hz q⟩
    obtain ⟨z', hz'⟩ : ∃ z' : ℤ, ∀ q : auxDef_9580 p, q.1.1 = l → ‖(z' : ℚ_[q.1.1]) - y q‖ ≤ ‖(l : ℚ_[q.1.1])‖ := by
      by_cases c : ∃ q : auxDef_9580 p, q.1.1 = l
      · obtain ⟨q, rfl⟩ := c
        obtain ⟨z', e⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨y q, aux_sym_2778 q⟩ : ℤ_[q.1.1]) (aux_sym_3122 q hl.pos)
        refine ⟨z', fun q' c => ?_⟩
        obtain rfl : q' = q := Subtype.ext (Subtype.ext c)
        exact ((dist_eq_norm' _ _).symm.trans_lt e).le
      · exact ⟨0, fun q e => (c ⟨q, e⟩).elim⟩
    refine ⟨z + m * z', fun q => ?_⟩
    rw [hy, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_sub_add_left_eq_sub, ← mul_sub, Nat.cast_mul, norm_mul, norm_mul,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases c : q.1.1 = l
    exacts [hz' q c, (i z' y q (aux_sym_2778 q)).trans_eq (aux_sym_10535 hl ⟨q.1, c⟩).symm]
theorem aux_mem_lem_2709 (h : M ∣ N) (u : k ∈ aux_sym_8795 D p N) : k ∈ aux_sym_8795 D p M := ⟨u.1, aux_sym_2605.2 fun q => (aux_sym_2605.1 u.2.1 q).mono (aux_sym_7175 q h), u.2.2⟩
theorem aux_eq_lem_13971 (h : a * a⁻¹ = 1) (j : ℕ) : (a⁻¹ * γ * a) ^ j = a⁻¹ * γ ^ j * a := (map_pow (aux_sym_4629 (mul_eq_one_comm.1 h) h) γ j).symm
theorem aux_lem_13843 (h : AuxNs3969 1 (a⁻¹ * γ * a)) (j : ℕ) : AuxNs3969 1 (a⁻¹ * γ ^ j * a) := by
  obtain ⟨o, u, h1, h2⟩ := h
  rw [← aux_eq_lem_13971 (mul_nonsing_inv _ (isUnit_of_mul_isUnit_right (det_mul (a⁻¹ * γ) a ▸ (isUnit_iff_isUnit_det _).1 u))), AuxNs3969,
    ← Matrix.inv_pow']
  simp only [Nat.cast_one, one_smul, aux_iff_lem_890] at h1 h2 ⊢
  exact ⟨o, u.pow j, fun q => (h1 q).pow j, fun q => (h2 q).pow j⟩

variable [Fact p.Prime]
variable (D p) in
theorem aux_sym_205 (h : m ≠ 0) : ∃ cl : aux_sym_5046 D.n (aux_sym_1633 p) → aux_sym_5046 D.n (ZMod m), ∀ a b, normDef_41 1 a 0 → normDef_41 1 b 0 → cl a = cl b → normDef_41 m a b := by
  choose! z hz using aux_lem_314 (p := p) h
  have k : ∀ a : aux_sym_5046 D.n (aux_sym_1633 p), normDef_41 1 a 0 → normDef_41 m (aux_sym_4055 p (aux_sym_3395 (a.map z))) a := fun a u i j q =>
    (congrArg (fun x => ‖x - a i j q‖) (Rat.cast_intCast _)).trans_le (hz _ (fun q => aux_iff_lem_890.1 u q i j) q)
  exact ⟨fun a => (a.map z).map Int.cast, fun a b u v e => aux_sym_2605.2 fun q => ((aux_sym_2605.1 (k a u) q).symm.trans (aux_sym_2605.1 (aux_lem_27584 aux_decl_168
    fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j).symm) q)).trans (aux_sym_2605.1 (k b v) q)⟩
theorem aux_mem_lem_1959 (h : k ∈ aux_sym_8795 D p M) (j : ℕ) : k ^ j ∈ aux_sym_8795 D p M := by
  induction j with
  | zero => rw [pow_zero]; exact aux_mem_lem_2615
  | succ j ih => rw [pow_succ]; exact aux_lem_15787 ih h

variable {C : D.AuxNs171} {e : aux_sym_6649 D C p} {P Q T P' Q' : aux_sym_3628 e}
def AuxNs2946 (P Q : aux_sym_3628 e) : Prop := ∃ d α, Nat.Coprime d p ∧ aux_sym_10430 D D d α ∧ Q.y = aux_sym_79 α P.y ∧ Q.a = aux_sym_4055 p α * P.a
theorem eq' (h : Eq P Q) : AuxNs2946 P Q := let ⟨d, c, α, a, b, f, _⟩ := h; ⟨d, α, c, a, b, f⟩
theorem aux_lem_11601 (h : Q.y = P.y) (h' : Q.a = P.a) : AuxNs2946 P Q :=
  ⟨1, 1, Nat.coprime_one_left p, aux_lem_5485, h.trans (aux_lem_7875 _).symm, by rw [aux_eq_lem_7028, one_mul, h']⟩
theorem AuxNs2946.symm (h : AuxNs2946 P Q) : AuxNs2946 Q P := let ⟨d, _, c, a, b, f⟩ := h
  ⟨d, _, c, aux_lem_33225 a, by rw [b, ← aux_lem_12298, aux_eq_lem_14076 a, aux_lem_7875], by rw [f, ← mul_assoc, aux_eq_lem_12667 a, one_mul]⟩
theorem AuxNs2946.trans (h : AuxNs2946 P Q) (h' : AuxNs2946 Q T) : AuxNs2946 P T := let ⟨_, _, c, a, b, f⟩ := h; let ⟨_, _, c', a', b', f'⟩ := h'
  ⟨_, _, c'.mul_left c, aux_lem_5129 a' a, by rw [b', b, aux_lem_12298], by rw [f', f, aux_eq_lem_7517, mul_assoc]⟩
theorem AuxNs2946.aux_decl_212 (h : AuxNs2946 P Q) (η) : AuxNs2946 (P.aux_decl_212 η) (Q.aux_decl_212 η) := let ⟨d, α, c, a, b, f⟩ := h
  ⟨d, α, c, a, b, (congrArg (· * η) f).trans (mul_assoc _ _ _)⟩
theorem AuxNs2946.eq (h : AuxNs2946 P Q) : ∃ E, Eq P ⟨Q.y, Q.a, E⟩ := let ⟨d, α, c, a, b, f⟩ := h
  ⟨P.E * aux_decl_38 α⁻¹, d, c, α, a, b, f, by rw [Matrix.mul_assoc, ← aux_eq_lem_12289, aux_eq_lem_14076 a, aux_eq_lem_8533, Matrix.mul_one]⟩
theorem AuxNs2946.aux_decl_7 (h : AuxNs2946 P Q) (o : P.AuxNs149) : Q.AuxNs149 := let ⟨_, _, _, a, b, f⟩ := h
  ⟨by rw [b]; exact e.aux_sym_2926 _ _ _ a o.1, by rw [f]; exact aux_mem_lem_2510 (aux_mem_lem_2260 a) o.2⟩
theorem aux_lem_3785 {δ : aux_sym_5527 D.n} (g : δ ∈ D.aux_sym_5807 3) (h : Q.y = aux_sym_47 δ P.y) (h' : Q.a = aux_sym_4055 p (aux_sym_5088 δ) * P.a) : AuxNs2946 P Q :=
  ⟨1, _, Nat.coprime_one_left p, aux_lem_11085 g, h.trans (aux_eq_lem_2869 _ _).symm, h'⟩
theorem aux_sym_4429 (h : AuxNs2946 P P') (h' : AuxNs2946 Q Q') (r : aux_sym_22 P' Q') : aux_sym_22 P Q :=
  let ⟨_, _, a, b, c⟩ := r; let ⟨_, a'⟩ := (h.trans (eq' a)).eq; let ⟨_, b'⟩ := (h'.trans (eq' b)).eq
  ⟨_, _, a', b', c⟩
theorem aux_lem_17345 (r : aux_sym_22 P Q) : P.AuxNs149 := by
  obtain ⟨P', Q', a, -, c, h⟩ := r
  obtain ⟨δ, g, ⟨i, s, -⟩, -⟩ := h 1 one_pos (Nat.coprime_one_left p)
  exact ((eq' a).trans (aux_lem_3785 (Q := ⟨_, _, P.E⟩) g rfl rfl)).symm.aux_decl_7 ⟨⟨i, s⟩, aux_mem_lem_2510 (aux_mem_lem_2260 (aux_lem_11085 g)) c.1⟩
theorem aux_mem_lem_859 (o : P.AuxNs149) : P.y ∈ D.X := let ⟨_, c⟩ := o.1; c.1
theorem aux_eq_lem_12382 (P : aux_sym_3628 e) (a b) : (P.aux_decl_212 a).aux_decl_212 b = P.aux_decl_212 (a * b) := congrArg (aux_sym_3628.mk P.y · P.E) (mul_assoc _ _ _)
theorem aux_eq_lem_9541 (P : aux_sym_3628 e) : P.aux_decl_212 1 = P := congrArg (aux_sym_3628.mk P.y · P.E) (mul_one _)
theorem aux_sym_177 {κ : Type} {x x' : κ → ℂ} (h : aux_sym_5591 x x') (j i) : x' j / x' i = x j / x i :=
  let ⟨_, z, e⟩ := h; e ▸ mul_div_mul_left _ _ z
theorem aux_lem_20292 {δ δ' : aux_sym_5527 D.n} (g : δ ∈ D.aux_sym_5807 3) (g' : δ' ∈ D.aux_sym_5807 3) {y y'} (m : y ∈ D.X) (m' : y' ∈ D.X)
    (h : AuxNs6498.aux_sym_5458 e.w C 3 0 (aux_sym_47 δ y) (aux_sym_47 δ' y')) : AuxNs6498.aux_sym_5458 e.w C 3 0 y y' := by
  have k : ∀ δ ∈ D.aux_sym_5807 3, ∀ y ∈ D.X, ∀ i, AuxNs6498.AuxStruct76 e.w C i (aux_sym_47 δ y) → AuxNs6498.AuxStruct76 e.w C i y ∧
      ∀ j, C.θ 3 (aux_sym_47 δ y) j / C.θ 3 (aux_sym_47 δ y) i = C.θ 3 y j / C.θ 3 y i := fun δ g y m i ⟨a, b, c, f⟩ => by
    have r := fun j => aux_sym_177 (((C.base 3 three_pos dvd_rfl).1.sep y m _ a).2 ⟨δ, g, rfl⟩) j i
    simp only [r] at c f
    exact ⟨⟨m, fun z => one_ne_zero ((div_self b).symm.trans ((r i).trans (by rw [z, zero_div]))), c, f⟩, r⟩
  obtain ⟨i, a, b, c⟩ := (e.aux_sym_9828.red _ _).1 h
  simp only [(k δ g y m i a).2, (k δ' g' y' m' i b).2] at c
  exact (e.aux_sym_9828.red _ _).2 ⟨i, (k δ g y m i a).1, (k δ' g' y' m' i b).1, c⟩
def aux_sym_2504 (P P' : aux_sym_3628 e) : Prop := ∃ u u', C.AuxNs1714 e.v.σ P.y P'.y u ∧ AuxNs6770 u u' ∧ P'.a = u' * P.a
theorem aux_sym_2504.aux_decl_212 (h : aux_sym_2504 P P') (η) : aux_sym_2504 (P.aux_decl_212 η) (P'.aux_decl_212 η) := let ⟨u, u', a, b, c⟩ := h
  ⟨u, u', a, b, (congrArg (· * η) c).trans (mul_assoc _ _ _)⟩
theorem aux_lem_823 {V : ValuationSubring ℂ} (x y : V) : IsLocalRing.residue V x = IsLocalRing.residue V y ↔ V.valuation (x - y : ℂ) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff]; rfl
omit [Fact p.Prime] in
theorem aux_eq_lem_10707 (e : Loc p) (x : e.w.V) (j : ℕ) : ∃ m : (e.v.σ ^ j) x ∈ e.w.V,
    IsLocalRing.residue _ (⟨_, m⟩ : e.w.V) = IsLocalRing.residue _ x ^ p ^ j := by
  induction j with
  | zero => exact ⟨x.2, (pow_one _).symm⟩
  | succ j ih =>
    obtain ⟨m, h⟩ := ih
    rw [pow_succ', pow_succ p, pow_mul, ← h, ← map_pow]
    exact ⟨(e.aux_sym_3482 _).2 ((e.v.fr _).1.trans_le ((e.aux_sym_3482 _).1 m)), (aux_lem_823 _ _).2 (aux_sym_484 e _ m)⟩

variable (h3 : 3 < p)
include h3
theorem aux_lem_25151 (u : a ∈ aux_sym_8795 D p 1) (v : b ∈ aux_sym_8795 D p 1) (h : normDef_41 m a b) : a * b⁻¹ ∈ aux_sym_8795 D p m :=
  have w := aux_lem_15787 u (aux_lem_17792 h3 v)
  ⟨w.1, aux_sym_2605.2 fun q => by
    rw [← aux_eq_lem_4967 h3 v.1, ← sub_mul, ← mul_one ‖_‖]; exact (aux_sym_2605.1 h q).mul (aux_iff_lem_890.1 v.2.2 q) (norm_nonneg _) one_pos.le, w.2.2⟩
theorem aux_mem_lem_1217 (u : t ∈ aux_sym_2902 D p) (u' : t' ∈ aux_sym_2902 D p) (h : AuxNs3969 N t) (h' : AuxNs3969 N t') (c : normDef_41 (3 * N ^ 2) ((N : aux_sym_1633 p) • t) ((N : aux_sym_1633 p) • t'))
    (v : κ ∈ aux_sym_8795 D p (3 * N ^ 2)) : t * κ * t'⁻¹ ∈ aux_sym_8795 D p 3 := by
  have k : ∀ t t' κ : aux_sym_5046 D.n (aux_sym_1633 p), t' ∈ aux_sym_2902 D p → AuxNs3969 N t → AuxNs3969 N t' → κ ∈ aux_sym_8795 D p (3 * N ^ 2) → ∀ q : auxDef_9580 p,
      aux_sym_2031 q ‖((3 * N ^ 2 : ℕ) : ℚ_[q.1.1])‖ ((N : aux_sym_1633 p) • t - (N : aux_sym_1633 p) • t') → aux_sym_2031 q ‖((3 : ℕ) : ℚ_[q.1.1])‖ (t * κ * t'⁻¹ - 1) := by
    intro t t' κ u' h h' v q c
    have o := aux_sym_3122 q h.1
    have c' : aux_sym_2031 q (‖(N : ℚ_[q.1.1])‖⁻¹ * ‖((3 * N ^ 2 : ℕ) : ℚ_[q.1.1])‖) (t - t') := fun i j => by
      rw [le_inv_mul_iff₀ o, ← norm_mul]
      rw [← smul_sub] at c
      exact c i j
    have := ((((aux_iff_lem_142 h.1).1 h.2.2.1 q).mul (aux_sym_2605.1 v.2.1 q) (by positivity) (norm_nonneg _)).add c').mul
      ((aux_iff_lem_142 h.1).1 h'.2.2.2 q) (by positivity) (by positivity)
    rw [mul_sub, mul_one, sub_add_sub_cancel, sub_mul, aux_eq_lem_4967 h3 u'] at this
    exact this.mono (le_of_eq (by rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]; field_simp))
  refine ⟨aux_mem_lem_2510 (aux_mem_lem_2510 u v.1) (aux_eq_lem_11680 h3 u').2, aux_sym_2605.2 fun q => k _ _ _ u' h h' v q (aux_sym_2605.1 c q), aux_iff_lem_890.2 fun q => ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (aux_eq_lem_4967 h3 u'), ← mul_assoc]
  exact (k _ _ _ u h' h (aux_lem_17792 h3 v) q (aux_sym_2605.1 c q).symm).aux_lem_16179 (aux_sym_10707 q 3) aux_lem_23791
theorem aux_mem_lem_1224 (g : γ ∈ aux_sym_2902 D p) (h : ∀ j, AuxNs3969 N (γ ^ j)) : γ ^ ((3 * N ^ 2) ^ (D.n * D.n)).factorial ∈ aux_sym_8795 D p 3 := by
  haveI : NeZero (3 * N ^ 2) := ⟨(mul_pos three_pos (pow_pos (h 0).1 2)).ne'⟩
  obtain ⟨cl, hc⟩ := aux_sym_205 D p (NeZero.ne (3 * N ^ 2))
  obtain ⟨i, j, n, c⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin ((3 * N ^ 2) ^ (D.n * D.n) + 1) =>
    cl ((N : aux_sym_1633 p) • γ ^ i.1)) (by simp [Matrix, pow_mul])
  generalize (3 * N ^ 2) ^ (D.n * D.n) = K at i j n c
  wlog l : j < i generalizing i j
  · exact this j i n.symm c.symm (n.lt_or_gt.resolve_right l)
  obtain ⟨s, hs⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt l) ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ i.2))
  have := aux_mem_lem_1217 h3 (aux_mem_lem_2534 g _) (aux_mem_lem_2534 g _) (h _) (h _) (hc _ _ (h _).2.2.1 (h _).2.2.1 c) aux_mem_lem_2615
  rw [mul_one, ← pow_sub_mul_pow γ (le_of_lt l : j.1 ≤ i.1), mul_assoc, aux_eq_lem_4967 h3 (aux_mem_lem_2534 g _), mul_one] at this
  rw [hs, pow_mul]
  exact aux_mem_lem_1959 this s
theorem aux_eq_lem_7456 (h : AuxNs2946 P Q) (u : P.a ∈ aux_sym_8795 D p 3) (v : Q.a ∈ aux_sym_8795 D p 3) : ∃ δ ∈ D.aux_sym_5807 3, Q.y = aux_sym_47 δ P.y := by
  obtain ⟨d, α, c, a, b, f⟩ := h
  have := aux_lem_15787 v (aux_lem_17792 h3 u)
  rw [f, mul_assoc, aux_eq_lem_4967 h3 u.1, mul_one] at this
  obtain ⟨δ, g, rfl⟩ := aux_lem_24660 a c three_pos (aux_sym_10146 h3) this
  exact ⟨δ, g, b.trans (aux_eq_lem_2869 _ _)⟩
theorem aux_lem_28324 (r : aux_sym_22 P Q) (u : P.a ∈ aux_sym_8795 D p 3) (v : Q.a ∈ aux_sym_8795 D p 3) (m : Q.y ∈ D.X) : AuxNs6498.aux_sym_5458 e.w C 3 0 P.y Q.y := by
  have o := aux_mem_lem_859 (aux_lem_17345 r)
  obtain ⟨P', Q', a, b, c, h⟩ := r
  have := aux_lem_15787 (aux_mem_lem_1566 h3 (k := Q'.a * P'.a⁻¹) fun M m l => (h M m l).imp fun δ g => ⟨g.1, aux_sym_2605.2 fun q => by
    have := ((aux_sym_2605.1 g.2.2 q).mono (aux_sym_7175 q (dvd_mul_left M 3))).mul (aux_iff_lem_890.1 c.2.2 q) (norm_nonneg _) one_pos.le
    rwa [mul_one, sub_mul, mul_assoc, aux_eq_lem_4967 h3 c.1, mul_one] at this⟩) c
  rw [mul_assoc, aux_eq_lem_16587 h3 c.1, mul_one] at this
  obtain ⟨δ, g, s, -⟩ := h 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨δ₁, g₁, e₁⟩ := aux_eq_lem_7456 h3 (eq' a) u c
  obtain ⟨δ₂, g₂, e₂⟩ := aux_eq_lem_7456 h3 (eq' b) v this
  rw [e₁, e₂, ← aux_eq_lem_2869, ← aux_eq_lem_2869 δ₁, ← aux_lem_12298, ← aux_lem_23664, aux_eq_lem_2869] at s
  exact aux_lem_20292 (mul_mem g g₁) g₂ o m s
theorem aux_lem_7529 (o : P.AuxNs149) : ∃ P', aux_sym_2504 P P' ∧ (P.a ∈ aux_sym_8795 D p 3 → P'.a ∈ aux_sym_8795 D p 3) ∧ aux_sym_5591 (fun i => e.v.σ (C.θ 3 P.y i)) (C.θ 3 P'.y) :=
  let ⟨y, u, m, c⟩ := aux_exists_lem_232 e (aux_mem_lem_859 o); let ⟨u', a, b⟩ := aux_mem_lem_667 h3 e m
  ⟨⟨y, u' * P.a, P.E⟩, ⟨u, u', m, b, rfl⟩, aux_lem_15787 a, c⟩
theorem aux_lem_13226 (h : aux_sym_2504 P P') (h' : aux_sym_2504 P Q') : AuxNs2946 P' Q' := by
  obtain ⟨u, u', a, b, c⟩ := h
  obtain ⟨v, v', a', b', c'⟩ := h'
  obtain ⟨δ, g, e1, e2⟩ := (aux_sym_2902.aux_lem_419 D (aux_sym_2902.auxDef_13783 C) _ _ _ _ a).2.1 1 (one_mem _) _ v (by
    rw [← aux_eq_lem_2869, show aux_sym_5088 (1 : aux_sym_5527 D.n) = 1 from L.aux_eq_lem_9070, aux_lem_7875]; exact a')
  refine aux_lem_3785 g e1 (c'.trans (by
    rw [c, ← mul_assoc]
    refine congrArg (· * _) (eq_of_prime_lem_114 aux_decl_168 h3 fun M l => aux_sym_2605.2 fun q => ?_)
    have := aux_sym_2605.1 (aux_lem_27584 aux_decl_168 (e2 M l.1)) q
    rw [Units.val_one, mul_one, aux_eq_lem_7136, aux_eq_lem_7517] at this
    exact ((aux_sym_2605.1 (b' M l.1 l.2.2) q).symm.trans this).trans ((aux_lem_8454 (norm_nonneg _)).aux_sym_828 (aux_sym_2605.1 (b M l.1 l.2.2) q)
      (norm_nonneg _) (aux_lem_23385 _) b.int)))

end aux_sym_6671.aux_sym_4504.B
