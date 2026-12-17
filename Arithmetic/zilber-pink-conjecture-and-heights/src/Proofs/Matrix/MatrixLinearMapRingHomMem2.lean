import Proofs.Matrix.MatrixSubmoduleLinearMap57

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_2295
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157
open aux_sym_6671.aux_sym_3000.Q (aux_iff_lem_1642 aux_sym_6375 aux_mem_lem_972 aux_lem_24486 aux_eq_lem_4433 aux_exists_lem_387 aux_lem_7875)
open aux_sym_6671.LT.A (B complex_eq_lem_416 aux_sym_364 aux_sym_10798 aux_sym_1428)
open aux_sym_6671.AuxNs6498.AuxNs6648 (aux_lem_4604)
open aux_sym_6671.aux_sym_2902 (aux_sym_9930 aux_sym_3395 aux_eq_lem_11509 aux_injective_lem_79 aux_lt_lem_165 aux_sym_8701 auxDef_13783 aux_sym_9260 aux_lem_4726 aux_lem_30736 aux_lem_32960)
open aux_sym_6671.aux_sym_2902.AuxStruct26 (aux_eq_lem_7136)
open aux_sym_6671.AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_10349 AuxNs104 finrankDef_2 aux_sym_6058 aux_decl_38 auxDef_501 auxDef_8790 AuxNs4222)
open aux_sym_6671.Top.AuxNs5526 (aux_sym_10497 linear_map_eq_of_matrix_lem_2 matrix_injective_lem_10 aux_eq_lem_14906 aux_eq_lem_6078)

variable {N M d j p : ℕ} {D D₁ : AuxStruct54} {c z : aux_sym_3583 D.n ℝ} {𝔱 U : aux_sym_5898 D.n} {h_step_7904 : aux_sym_5898 D₁.n} {φ : aux_sym_9930 D.n D₁.n ℤ} {v : aux_sym_360 p}
theorem aux_sym_7446 {m n : ℕ} (hp : p.Prime) (h : m ≤ n) (a : M ∈ auxDef_501 n p) : M ∈ auxDef_501 m p := ⟨a.1, fun l b e k => a.2 l b e (by
  have := Fact.mk b
  rw [card_GL_field, ZMod.card, hp.dvd_mul] at k ⊢
  refine k.imp_right fun k => ?_
  obtain ⟨i, -, k⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 k
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  refine (k.mul_right (l ^ r)).trans ?_
  rw [Nat.sub_mul, ← pow_add, ← pow_add]
  exact Finset.dvd_prod_of_mem (fun i : Fin (m + r) => l ^ (m + r) - l ^ (i : ℕ)) (Finset.mem_univ (i.addNat r)))⟩
theorem iff_of_subring_complex_lem {O : Subring ℂ} {a : ℂ} : a ∈ (aux_sym_9339 O N).I ↔ ∃ w ∈ O, a = N * w := exists_congr fun _ => and_congr_right fun _ => eq_comm
theorem complex_mem_of_subring_lem {O : Subring ℂ} (h : M ∣ N) : (N : ℂ) ∈ (aux_sym_9339 O M).I := let ⟨r, e⟩ := h; iff_of_subring_complex_lem.2 ⟨r, natCast_mem _ r, by simp [e]⟩
theorem mem_of_prime_coprime_lem (J : AuxNs6176) (e : J.O = v.V.toSubring) (hp : p.Prime) (h : d.Coprime p) {a : ℂ} (k : d * a ∈ J.I) : a ∈ J.I := by
  have u := eq_of_prime_coprime_lem_2 (v := v) hp h
  have := J.mul (d : ℂ)⁻¹ (e ▸ (v.V.valuation_le_one_iff _).1 (by rw [map_inv₀, u, inv_one])) _ k
  rwa [inv_mul_cancel_left₀ fun z => by simp [z] at u] at this
theorem aux_eq_zero_lem_1778 {a} {y} (h : aux_sym_8701 D y (aux_sym_7755 a)) : D.aux_sym_905 y *ᵥ aux_sym_364 a = 0 :=
  aux_eq_lem_2136 a ▸ (LT.A.aux_eq_lem_7569 y (aux_sym_8218 (aux_sym_7755 a))).symm.trans ((congrArg aux_sym_135 h).trans (funext fun _ => Complex.ofReal_zero))
theorem aux_lem_23436 (y : aux_sym_3583 D.n ℝ) (ω ω' : ℂ) : 1 + (ω - 1) • D.pm y + (ω' - 1) • D.aux_sym_68 y =
    1 + (Complex.I * (ω - ω') / 2) • D.aux_sym_905 y + (1 - (ω + ω') / 2) • D.aux_sym_905 y ^ 2 := by
  rw [AuxStruct54.pm, AuxStruct54.aux_sym_68]; match_scalars <;> ring

section
variable (l : AuxNs3273 c 𝔱 U D₁ h_step_7904 φ z)
include l
theorem aux_sym_18 : ∃ ψ : aux_sym_9930 D₁.n D.n ℤ, ψ * φ = 1 ∧ ∀ x ∈ U, aux_sym_3395 φ *ᵥ aux_sym_3395 ψ *ᵥ x = x := by
  obtain ⟨P, hP⟩ := aux_sym_2932 U
  choose x hx using fun j => (l.aux_sym_4565.2.2 (P *ᵥ Pi.single j 1)).1 (aux_eq_lem_11509 P _ ▸ (hP _).1)
  have e : φ * of (fun i j => x j i) = P := ext_of_mulVec_single fun j => by rw [hx, ← mulVec_mulVec, mulVec_single_one]; rfl
  refine ⟨of fun i j => x j i, aux_sym_10497 l.aux_sym_4565.2.1 ?_, fun y u => by rw [mulVec_mulVec, ← aux_eq_lem_7136, e, (hP y).2 u]⟩
  rw [← Matrix.mul_assoc, e, Matrix.mul_one]
  exact ext_iff_mulVec.2 fun a => aux_injective_lem_79 (by rw [← mulVec_mulVec, aux_eq_lem_11509 P]; exact (hP _).2 ((l.aux_sym_4565.2.2 _).2 ⟨a, rfl⟩))
theorem aux_lem_1688 {x} (h : aux_sym_10798 φ *ᵥ x = 0) : x = 0 := by
  obtain ⟨ψ, e, -⟩ := aux_sym_18 l
  rw [← one_mulVec x, ← Matrix.map_one (Int.cast : ℤ → ℂ) Int.cast_zero Int.cast_one, ← e]
  exact (congrArg (· *ᵥ x) (aux_eq_lem_13895 ψ φ)).trans (by rw [← mulVec_mulVec, h, mulVec_zero])
theorem aux_decl_286 (x) : aux_sym_3395 φ *ᵥ x ∈ U := (aux_eq_lem_6078 l.aux_sym_4565.2.2).ge ⟨x, trivial, rfl⟩
theorem aux_sym_1588 : c = aux_sym_4062 (aux_sym_3395 φ) *ᵥ D₁.y₀ + z := (aux_eq_lem_14906 φ).symm ▸ l.pt.1
theorem aux_decl_296 (y) : D.aux_sym_905 (aux_sym_4062 (aux_sym_3395 φ) *ᵥ y + z) * aux_sym_10798 φ = aux_sym_10798 φ * D₁.aux_sym_905 y := by
  have := congrArg (·.map Complex.ofRealHom) (aux_eq_lem_899 l.aux_sym_4565.1 y)
  simp only [Matrix.map_mul] at this
  rw [AuxStruct54.aux_sym_905, AuxStruct54.aux_sym_905, complex_eq_lem_106, complex_eq_lem_106, show aux_sym_10798 φ = (aux_sym_4062 (aux_sym_3395 φ)).map Complex.ofRealHom from Matrix.ext fun _ _ => by simp [aux_sym_10798, aux_sym_4062]]
  exact this
theorem aux_sym_2498 : D.aux_sym_905 c * aux_sym_10798 φ = aux_sym_10798 φ * D₁.aux_sym_905 D₁.y₀ := (congrArg (D.aux_sym_905 · * aux_sym_10798 φ) (aux_sym_1588 l)).trans (aux_decl_296 l _)
theorem aux_decl_167 {ψ : aux_sym_9930 D₁.n D.n ℤ} (h2 : ∀ x ∈ U, aux_sym_3395 φ *ᵥ aux_sym_3395 ψ *ᵥ x = x) {α} (h : D.Hom D α) (f : ∀ a ∈ 𝔱, α *ᵥ a = a) :
    α * aux_sym_3395 φ = aux_sym_3395 φ * (aux_sym_3395 ψ * α * aux_sym_3395 φ) ∧ D₁.Hom D₁ (aux_sym_3395 ψ * α * aux_sym_3395 φ) := by
  have e : α * aux_sym_3395 φ = aux_sym_3395 φ * (aux_sym_3395 ψ * α * aux_sym_3395 φ) := ext_iff_mulVec.2 fun x => by
    simp only [← mulVec_mulVec]; exact (h2 _ (aux_sym_4428 l.one.2.1 l.one.2.2.2.1 h.1 f (aux_decl_286 l x))).symm
  generalize aux_sym_3395 ψ * α * aux_sym_3395 φ = β at e ⊢
  have iq := linear_map_eq_of_matrix_lem_2 l.aux_sym_4565.2.1
  have lie : ∀ x, aux_sym_3395 φ * ad D₁.L ℚ x = ad D.L ℚ (aux_sym_3395 φ *ᵥ x) * aux_sym_3395 φ := l.aux_sym_4565.1.lie
  refine ⟨e, fun x => aux_sym_10497 (φ := aux_sym_3395 φ) (LinearMap.ker_eq_bot.1 iq) ?_, fun y u => ?_⟩
  · rw [← Matrix.mul_assoc (aux_sym_3395 φ) β, ← e, Matrix.mul_assoc α, lie, ← Matrix.mul_assoc α, h.1, ← Matrix.mul_assoc (aux_sym_3395 φ), lie,
      Matrix.mul_assoc, Matrix.mul_assoc, e, mulVec_mulVec, mulVec_mulVec, e]
  have aux_sym_9820 : z ∈ aux_sym_4713 𝔱 := (add_mem_cancel_left (aux_sym_2070.2 (l.tor.le.trans inf_le_right)
    ((aux_lem_7492 _).ge ⟨_, l.one.1.1.1.2.2, rfl⟩))).1 ((aux_sym_1588 l).subst (motive := (· ∈ aux_sym_4713 𝔱)) l.one.2.1.1.2.2)
  have az : aux_sym_4062 α *ᵥ z = z :=
    aux_lem_31391 (W := LinearMap.eqLocus (aux_sym_4062 α).mulVecLin .id).2 (fun a o => (eq_of_matrix_lem_481 α a).trans (congrArg _ (f a o))) aux_sym_9820
  have k : aux_sym_4062 α *ᵥ (aux_sym_4062 (aux_sym_3395 φ) *ᵥ y + z) = aux_sym_4062 (aux_sym_3395 φ) *ᵥ aux_sym_4062 β *ᵥ y + z := by
    rw [mulVec_add, az, mulVec_mulVec, ← aux_eq_lem_15563, e, aux_eq_lem_15563, ← mulVec_mulVec]
  obtain ⟨y', u', q⟩ := l.pt.2.le (show aux_sym_4062 (aux_sym_3395 φ) *ᵥ aux_sym_4062 β *ᵥ y + z ∈ D.aux_sym_179 U c from ⟨k ▸ h.2 _ (l.aux_sym_4565.1.mem y u), by
    rw [congrArg (_ - ·) (aux_sym_1588 l), add_sub_add_right_eq_sub, ← mulVec_sub]
    exact comap_iff_of_matrix_lem.1 (aux_sym_2070.2 (fun x _ => aux_decl_286 l x) aux_lem_29828)⟩)
  rw [← aux_eq_lem_14906] at q
  exact (matrix_injective_lem_10 iq (add_right_cancel q)).subst (motive := (· ∈ D₁.X)) u'
theorem aux_sym_81 {δ : aux_sym_5046 D.n ℚ} (t : aux_sym_6522 v c 𝔱 δ) : ∃ δ₁ : aux_sym_5046 D₁.n ℚ, aux_sym_6522 v D₁.y₀ h_step_7904 δ₁ ∧ δ * aux_sym_3395 φ = aux_sym_3395 φ * δ₁ := by
  obtain ⟨ψ, h1, h2⟩ := aux_sym_18 l
  obtain ⟨⟨j, aux_sym_3336, hm, β, hb, aux_sym_7635, aux_sym_4725, aux_sym_9054⟩, f, ⟨k, A, e⟩, ty⟩ := t
  obtain ⟨a1, a2⟩ := aux_decl_167 l h2 hm f
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_decl_167 l h2 hb fun a u => (congrArg (β *ᵥ ·) (f a u)).symm.trans (by rw [mulVec_mulVec, aux_sym_7635, one_mulVec])
  have aux_sym_1323 : aux_sym_3395 ψ * aux_sym_3395 φ = 1 := by rw [← aux_eq_lem_7136, h1]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have sc : ∀ X : aux_sym_5046 D.n ℚ, (∀ i k, ((p ^ j : ℕ) * X i k).den = 1) → ∀ i k, ((p ^ j : ℕ) * (aux_sym_3395 ψ * X * aux_sym_3395 φ) i k).den = 1 :=
    fun X h => let ⟨A, e⟩ := aux_iff_lem_1642.1 h; aux_iff_lem_1642.2 ⟨ψ * A * φ, by rw [aux_eq_lem_7136, aux_eq_lem_7136, e, Matrix.mul_smul, Matrix.smul_mul]⟩
  refine ⟨_, ⟨⟨j, aux_sym_3336, a2, _, aux_sym_6691, by rw [Matrix.mul_assoc, ← a1, Matrix.mul_assoc, ← Matrix.mul_assoc β, aux_sym_7635, Matrix.one_mul, aux_sym_1323],
    by rw [Matrix.mul_assoc, ← aux_sym_8407, Matrix.mul_assoc, ← Matrix.mul_assoc δ, aux_sym_4725, Matrix.one_mul, aux_sym_1323],
    fun i k => ⟨sc δ (fun i k => (aux_sym_9054 i k).1) i k, sc β (fun i k => (aux_sym_9054 k i).2) k i⟩⟩, fun a u => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, f (aux_sym_3395 φ *ᵥ a) (l.tor.le ⟨a, u, rfl⟩).2, mulVec_mulVec, aux_sym_1323, one_mulVec],
    ⟨k, ψ * A * φ, ?_⟩, fun x r s x0 w w' => ty (aux_sym_10798 φ *ᵥ x) r s (mt (aux_lem_1688 l) x0) ?_ ?_⟩, a1⟩
  · show _ = _ • aux_sym_3395 _
    rw [aux_eq_lem_7136, aux_eq_lem_7136, ← Matrix.smul_mul, ← Matrix.mul_smul, ← show _ = _ • aux_sym_3395 A from e, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, aux_sym_1323]
  · rw [aux_sym_8511, smul_mulVec] at w ⊢
    rw [← mulVec_smul (aux_sym_10798 φ), ← w, mulVec_smul, mulVec_mulVec, mulVec_mulVec]
    exact congrArg (_ • · *ᵥ x) (aux_sym_2498 l)
  · rw [← mulVec_smul, ← w', mulVec_mulVec, mulVec_mulVec, aux_sym_4538 a1]
theorem aux_decl_44 (J : AuxNs6176) (hN : (N : ℂ) ∈ J.I) {g : aux_sym_5046 D.n ℂ} {g₁ : aux_sym_5046 D₁.n ℂ} {u : aux_sym_5046 D.n ℤ} {u₁ : aux_sym_5046 D₁.n ℤ} (e : g * aux_sym_10798 φ = aux_sym_10798 φ * g₁)
    (cg : aux_sym_2711 N (u * φ) (φ * u₁)) {x : aux_sym_3583 D.n ℂ} (a : x ∈ aux_sym_13 U) (o : ∀ i, x i ∈ J.O) 
    (k : ∀ x₁ : aux_sym_3583 D₁.n ℂ, (∀ i, x₁ i ∈ J.O) → aux_sym_10798 φ *ᵥ x₁ = x → ∀ i, ((g₁ - aux_sym_10798 u₁) *ᵥ x₁) i ∈ J.I) (i) :
    ((g - aux_sym_10798 u) *ᵥ x) i ∈ J.I := by
  obtain ⟨ψ, -, h⟩ := aux_sym_18 l
  have q : aux_sym_10798 φ *ᵥ aux_sym_10798 ψ *ᵥ x = x := aux_lem_4604 (V := LinearMap.eqLocus ((aux_sym_10798 φ).mulVecLin ∘ₗ (aux_sym_10798 ψ).mulVecLin) .id).2 (fun a u =>
    ((LT.A.aux_eq_lem_12289 φ _).trans (congrArg _ (LT.A.aux_eq_lem_12289 ψ a))).symm.trans (congrArg _ (h a u))) a
  have aux_sym_9003 := J.aux_sym_2701 (J.aux_sym_7654 ψ) o
  generalize aux_sym_10798 ψ *ᵥ x = y at q aux_sym_9003
  subst q
  rw [show (g - aux_sym_10798 u) *ᵥ aux_sym_10798 φ *ᵥ y = aux_sym_10798 φ *ᵥ (g₁ - aux_sym_10798 u₁) *ᵥ y - (aux_sym_10798 (u * φ) - aux_sym_10798 (φ * u₁)) *ᵥ y by
    rw [mulVec_mulVec, mulVec_mulVec, ← sub_mulVec, aux_eq_lem_13895, aux_eq_lem_13895, Matrix.sub_mul, Matrix.mul_sub, e, sub_sub_sub_cancel_right]]
  exact sub_mem (J.aux_sym_4208 (J.aux_sym_7654 φ) (k y aux_sym_9003 rfl) i) (J.aux_sym_180 (J.aux_decl_314 hN cg) aux_sym_9003 i)
theorem aux_lem_1928 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_1771 : aux_sym_2902.aux_sym_9258) (pc : aux_sym_2902.aux_sym_5976) {C : D.AuxNs171} {C₁ : D₁.AuxNs171} {σ u u₁} (m₁ : C₁.AuxNs1714 σ D₁.y₀ D₁.y₀ u₁)
    (m : C.AuxNs1714 σ c c u) (hN : 0 < N) : aux_sym_2711 N (u N * φ) (φ * u₁ N) := fun i k => by
  obtain ⟨b, A, -, e, h, h'⟩ := aux_lem_290 aux_sym_10256 aux_sym_1771 (pc D₁ D C₁ C) ((aux_sym_1588 l).symm.subst (motive := aux_sym_2902.aux_sym_3505 D₁ D ⊤ (aux_sym_3395 φ) D₁.y₀)
    (aux_lem_18319 l.aux_sym_4565.1 l.one.1.2.1)) m₁ m hN (a := Pi.single k 1) trivial (aux_eq_lem_11509 φ _)
  obtain rfl := aux_injective_lem_79 (e.trans (aux_eq_lem_11509 φ b).symm)
  have := dvd_sub (h' i) (aux_lem_28156 φ h i)
  rwa [← Pi.sub_apply, mulVec_sub, sub_sub_sub_cancel_right, mulVec_mulVec, mulVec_mulVec, ← sub_mulVec, mulVec_single_one] at this
end

theorem aux_lem_3868 : aux_sym_9224 D 1 := ⟨one_mul _, fun x => by simp⟩
variable (hp : p.Prime) (b : aux_sym_6058 D c 𝔱) (G : AuxStruct27 c 𝔱 d) (dp : d.Coprime p) {C : D.AuxNs171} {σ : ℂ ≃+* ℂ} {u : ℕ → aux_sym_5046 D.n ℤ}
  (m : C.AuxNs1714 σ c c u)
include hp b G dp m
theorem aux_sym_4870 {E} (ce : aux_sym_9224 D E) (kl : ∀ x, auxDef_8242 D x ↔ E *ᵥ x = x) (aux_sym_5086 : ∀ i j, E i j ∈ v.V) {δ : aux_sym_5046 D.n ℚ} (hm : aux_sym_10576 D.L δ)
    (fx : ∀ a, aux_sym_8701 D c a → aux_decl_38 δ *ᵥ LT.A.aux_decl_38 a = LT.A.aux_decl_38 a) (M0 : 0 < M * d) (h : ∀ U, finrankDef_2 c 𝔱 U → ∃ (D₁ : AuxStruct54) (h_step_7904 : _)
      (φ : aux_sym_9930 D.n D₁.n ℤ) (z : _) (δ₁ : aux_sym_5046 D₁.n ℚ) (u₁ : aux_sym_5046 D₁.n ℤ),
      AuxNs3273 c 𝔱 U D₁ h_step_7904 φ z ∧ δ * aux_sym_3395 φ = aux_sym_3395 φ * δ₁ ∧ aux_sym_2711 (M * d * p ^ j) (u (M * d * p ^ j) * φ) (φ * u₁) ∧ aux_sym_9214 v (M * d) j δ₁ (aux_sym_3395 u₁)) :
    aux_sym_9214 v M j δ (aux_sym_3395 (u (M * p ^ j))) := by
  have aux_sym_3759 := mul_pos M0 (pow_pos hp.pos j)
  have wf := (C.wf _ _ _ _ m).2.2.2.2 _ aux_sym_3759
  have hc : aux_sym_10576 D.L (aux_decl_38 δ) := Top.U.aux_sym_10518.aux_decl_221 ℂ hm
  have co := aux_lem_4726 (aux_sym_6375 m (M * p ^ j) _ aux_sym_3759 ⟨d, mul_right_comm _ _ _⟩)
  have fx' : ∀ a, (∀ y ∈ D.X, aux_sym_8701 D y (aux_sym_7755 a)) → aux_decl_38 δ *ᵥ aux_sym_364 a = aux_sym_364 a := fun a r => aux_eq_lem_2136 a ▸ fx _ (r c b.1.1)
  refine ⟨(aux_iff_lem_1045 hp.ne_zero).2 fun i k => ?_, fun x o r i => ?_⟩
  · have n := complex_mem_of_subring_lem (O := aux_decl_54 p) (Dvd.intro (p ^ j) (rfl (a := M * d * p ^ j)))
    obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := iff_of_subring_complex_lem.1 (aux_sym_216 _ b G n wf hc aux_lem_3868 (complex_mem_of_subring_lem_3 _)
      (fun a r => ⟨one_mulVec _, fx' a r⟩) (fun U r x a o _ => by
        obtain ⟨_, _, _, _, _, _, l, e, cg, s⟩ := h U r
        exact aux_decl_44 l _ n (aux_sym_4538 e) cg a o fun x₁ o₁ _ => AuxNs6176.aux_sym_180 _ (aux_eq_lem_10765 _ ▸ (aux_iff_lem_1045 hp.ne_zero).1 s.1) o₁) i k)
    rw [mul_one, Nat.cast_mul, mul_comm _ (d : ℂ), mul_assoc (d : ℂ), mul_right_inj' (Nat.cast_ne_zero.2 (pos_of_mul_pos_right M0
      M.zero_le).ne')] at aux_sym_2416
    have := add_mem (iff_of_subring_complex_lem.2 ⟨w, aux_sym_3055, aux_sym_2416⟩) (AuxNs6176.aux_decl_314 _ (complex_mem_of_subring_lem (Dvd.intro _ rfl)) co i k)
    rwa [← Matrix.add_apply, sub_add_sub_cancel, ← aux_eq_lem_10765] at this
  have n := complex_mem_of_subring_lem (O := v.V.toSubring) (Dvd.intro_left (M * d) (rfl (a := M * d * p ^ j)))
  have := add_mem (AuxNs6176.aux_sym_180 _ (fun i k => mem_of_prime_coprime_lem _ rfl hp dp (aux_sym_216 _ b G n wf hc ce aux_sym_5086
    (fun a r => ⟨(kl _).1 fun y t => aux_eq_zero_lem_1778 (r y t), fx' a r⟩) (fun U r x a o q => by
      obtain ⟨_, _, _, _, _, _, l, e, cg, s⟩ := h U r
      refine aux_decl_44 l _ n (aux_sym_4538 e) cg a o fun x₁ o₁ t i => iff_of_subring_complex_lem.2 ?_
      rw [← aux_eq_lem_10765, ← aux_eq_lem_10887, Nat.cast_pow]
      exact s.2 x₁ o₁ (fun y w => aux_lem_1688 l (by
        rw [mulVec_mulVec, ← aux_decl_296 l, ← mulVec_mulVec, t, (kl x).2 q _ (l.aux_sym_4565.1.mem y w)])) i) i k)) o i)
    (AuxNs6176.aux_sym_180 _ (AuxNs6176.aux_decl_314 _ (complex_mem_of_subring_lem (Dvd.intro_left _ rfl)) co) o i)
  rw [← mulVec_mulVec, (kl x).1 r, ← Pi.add_apply, ← add_mulVec, sub_add_sub_cancel, iff_of_subring_complex_lem, Nat.cast_pow, ← aux_eq_lem_10765] at this
  exact (aux_eq_lem_10887 _ _).symm ▸ this
theorem aux_sym_1403 {ω ω' : ℂ} (e : ω * ω' = 1) (h : ∀ U, finrankDef_2 c 𝔱 U → ∃ (D₁ : AuxStruct54) (h_step_7904 : _) (φ : aux_sym_9930 D.n D₁.n ℤ) (z : _) (u₁ : aux_sym_5046 D₁.n ℤ),
      AuxNs3273 c 𝔱 U D₁ h_step_7904 φ z ∧ aux_sym_2711 p (u p * φ) (φ * u₁) ∧
      ∀ i j, v.V.valuation ((aux_decl_38 (aux_sym_3395 u₁) - (1 + (ω - 1) • D₁.pm D₁.y₀ + (ω' - 1) • D₁.aux_sym_68 D₁.y₀) : aux_sym_5046 D₁.n ℂ) i j) < 1) (i k) :
    v.V.valuation ((aux_decl_38 (aux_sym_3395 (u p)) - (1 + (ω - 1) • D.pm c + (ω' - 1) • D.aux_sym_68 c)) i k) < 1 := by
  have aux_sym_2220 : ∀ {n : ℕ} (A : aux_sym_5046 n ℤ) (X : aux_sym_5046 n ℂ) i j, v.V.valuation ((aux_decl_38 (aux_sym_3395 A) - X) i j) < 1 ↔ (X - aux_sym_10798 A) i j ∈ (aux_sym_4537 v.V).I :=
    fun A X i j => by rw [aux_eq_lem_10765, Matrix.sub_apply, v.V.valuation.map_sub_swap]; rfl
  simp only [aux_lem_23436, aux_sym_2220] at h ⊢
  have := mem_of_prime_coprime_lem (aux_sym_4537 v.V) rfl hp dp (aux_sym_216 (aux_sym_4537 v.V) b G v.lt ((C.wf _ _ _ _ m).2.2.2.2 _ hp.pos)
    (aux_sym_7321 (complex_eq_lem_155 (connectedComponentIn_subset _ _ b.1.1)) (a := Complex.I * (ω - ω') / 2) (b := 1 - (ω + ω') / 2)
      (by linear_combination e + (ω - ω') ^ 2 / 4 * Complex.I_sq)) aux_lem_3868 (complex_mem_of_subring_lem_3 _) (fun a r => ⟨one_mulVec _, by
        have : ad D.L ℂ (aux_sym_135 c) *ᵥ aux_sym_364 a = 0 := aux_eq_zero_lem_1778 (r c b.1.1)
        simp only [add_mulVec, smul_mulVec, one_mulVec, sq, ← mulVec_mulVec, this, mulVec_zero, smul_zero, add_zero]⟩)
    (fun U r x a o _ => by
      obtain ⟨D₁, _, φ, _, _, l, cg, s⟩ := h U r
      have q : ad D.L ℂ (aux_sym_135 c) * aux_sym_10798 φ = _ := aux_sym_2498 l
      refine aux_decl_44 l (aux_sym_4537 v.V) v.lt ?_ cg a o fun x₁ o₁ _ => AuxNs6176.aux_sym_180 (aux_sym_4537 v.V) s o₁
      simp only [sq, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc, q]
      rw [← Matrix.mul_assoc (ad D.L ℂ _), q, Matrix.mul_assoc]) i k)
  rwa [mul_one] at this

omit hp b G dp m
theorem aux_lem_22573 : auxDef_6340 := by
  rintro ⟨-, -, -, -, -, -, -, -, -, -, pc, -, -, sp, -⟩ aux_sym_10256 aux_sym_1771 aux_sym_3939 aux_sym_3081 aux_sym_1168 - sub rc aux_sym_6427 D C c 𝔱 ⟨S⟩ b
  obtain ⟨d, d0, G⟩ := gen sp b
  obtain ⟨E, ce, kl, aux_sym_5086⟩ := aux_sym_3763 D
  have : Finite {U // finrankDef_2 c 𝔱 U} := (aux_sym_1168 D c 𝔱 b).2.1
  choose D₁ h_step_7904 φ z l using fun U : {U // finrankDef_2 c 𝔱 U} => sub D c 𝔱 U b U.2
  choose K f k using fun U => aux_sym_3081 (D₁ U) (S.C _) _ 3 (aux_sym_1168 _ _ _ (l U).one.1.1).1 three_pos dvd_rfl
  have mk := aux_lem_13018 fun U => of_prime_lem_76 (aux_sym_3939.1 (K U) (f U)) fun p v _ h σ t => (k U σ (h σ t)).2.1
  have r := fun U => rc _ (S.C _) _ (l U).one.1
  have o : aux_sym_10576 D.L (1 : aux_sym_5046 D.n ℚ) ∧ ∀ a, aux_sym_8701 D c a → aux_decl_38 1 *ᵥ LT.A.aux_decl_38 a = LT.A.aux_decl_38 a := ⟨fun x => by simp, fun a _ => by rw [aux_eq_lem_8533, one_mulVec]⟩
  have a := aux_lem_22987 (aux_lem_22987 mk aux_sym_5086) (aux_lem_22987 (coprime_lem_3 d0) (coprime_lem_3 three_pos))
  refine ⟨⟨of_prime_lem_76 (aux_lem_22987 (aux_lem_22987 a (aux_lem_24926 (aux_mem_lem_972 D.n d0))) (aux_lem_13018 fun U => (r U).1))
      fun p v hp ⟨⟨⟨⟨mk, aux_sym_5086⟩, dp, _⟩, al⟩, h⟩ M aux_sym_2996 σ u F m => aux_sym_4870 hp b G dp m ce kl aux_sym_5086 o.1 o.2 (mul_pos aux_sym_2996.1 d0) fun U t => ?_,
    aux_lem_25320 (ι := _ ⊕ _) (R := Sum.elim _ fun U p v => AuxNs4126 (K U) v.V p) (Sum.forall.2 ⟨fun U => (r U).2, fun U =>
      ⟨K U, f U, 1, one_pos, fun _ _ _ _ _ _ s => s⟩⟩) a fun p v hp h ⟨⟨mk, aux_sym_5086⟩, dp, aux_sym_838⟩ M j aux_sym_3979 => ?_⟩,
    aux_lem_25320 (fun U => aux_sym_6427 _ (S.C _) _ (l U).one.1) a fun p v hp h ⟨⟨mk, _⟩, dp, _⟩ σ u π F m e => aux_sym_1403 hp b G dp m ?_ fun U t => ?_⟩
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, aux_lem_1928 (l _) aux_sym_10256 aux_sym_1771 pc m₁ m (by simpa using ⟨aux_sym_2996.1, d0⟩), h _ _ (aux_sym_7446 hp (by
      simpa using LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 (linear_map_eq_of_matrix_lem_2 (l ⟨U, t⟩).aux_sym_4565.2.1))) (aux_lem_24486 aux_sym_2996 al)) σ u₁ F m₁⟩
  · have M0 := mul_pos (Nat.pos_of_ne_zero (n := M) (by rintro rfl; exact hp.one_lt.ne' (by simpa using aux_sym_3979))) d0
    have aux_sym_3759 := mul_pos M0 (pow_pos hp.pos j)
    refine ⟨fun σ u F m => aux_sym_4870 hp b G dp m ce kl aux_sym_5086 o.1 o.2 M0 fun U t => ?_, fun δ ty σ u F m =>
      aux_sym_4870 hp b G dp m ce kl aux_sym_5086 ty.1.choose_spec.2.1.1 (fun _ => aux_lem_2095 hp aux_sym_838 b ty) M0 fun U t => ?_⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
      exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, aux_lem_1928 (l _) aux_sym_10256 aux_sym_1771 pc m₁ m aux_sym_3759, (h (.inl ⟨U, t⟩) _ j (aux_sym_3979.mul_left dp)).1 σ u₁ F m₁⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inr ⟨h (.inr ⟨U, t⟩), F⟩)
      obtain ⟨δ₁, t₁, e⟩ := aux_sym_81 (l ⟨U, t⟩) ty
      exact ⟨_, _, _, _, δ₁, _, l ⟨U, t⟩, e, aux_lem_1928 (l _) aux_sym_10256 aux_sym_1771 pc m₁ m aux_sym_3759, (h (.inl ⟨U, t⟩) _ j (aux_sym_3979.mul_left dp)).2 δ₁ t₁ σ u₁ F m₁⟩
  · have : π ≠ 0 := by
      rintro rfl
      exact hp.ne_zero (by simpa [Nat.sub_ne_zero_of_lt hp.one_lt] using e)
    rw [div_mul_div_cancel₀ this, div_self ((map_ne_zero σ).2 this)]
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, _, l ⟨U, t⟩, aux_lem_1928 (l _) aux_sym_10256 aux_sym_1771 pc m₁ m hp.pos, h _ σ u₁ π F m₁ e⟩

end aux_sym_6671.aux_sym_3000.aux_sym_2295
