import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero10
import Proofs.Polynomial.PolyMatrixLocalizationLe
import Proofs.MvPolynomial.MvpolyPolyMatrixLt7
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly108

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_8015
open Matrix Polynomial
open L (aux_sym_10576)
open aux_sym_7836 (AuxNs34 aux_sym_3395 aux_sym_10647)
open AuxNs5964 (aux_sym_638 aux_lem_31479)
variable {p n : ℕ} {δ : aux_sym_5046 n ℚ}
theorem eq_of_complex_lem_528 {a : ℚ} (h : IsIntegral ℤ (a : ℂ)) : ∃ k : ℤ, (k : ℚ) = a :=
  IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (B := ℂ)).1 h)
theorem aux_decl_371 (a : ℂ) (h : ∀ σ : ℂ ≃+* ℂ, σ a = a) (i : IsIntegral ℤ a) : ∃ k : ℤ, a = k := by
  obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 (AuxNs5964.aux_lem_2095 ⊥ fun σ _ => h σ)
  obtain ⟨k, rfl⟩ := eq_of_complex_lem_528 i
  exact ⟨k, map_intCast _ _⟩
theorem alg_hom_complex_eq_of_poly_lem_3 (P : ℚ[X]) : aeval (AuxNs6498.aux_decl_38 δ) (P.map (algebraMap ℚ ℂ)) = AuxNs6498.aux_decl_38 (aeval δ P) :=
  (aeval_map_algebraMap _ _ _).trans (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ P)
abbrev aux_sym_9152 (δ : aux_sym_5046 n ℚ) := (aux_lem_31479 δ).toFinset
theorem aux_sym_6506 {b : ℂ} : b ∈ aux_sym_9152 δ ↔ b ∈ aux_sym_638 δ := Set.Finite.mem_toFinset _
theorem aux_sym_6831 {x : aux_sym_9152 δ → ℂ} (h : aux_sym_6671.aux_sym_8015.Eqv x) : ∃ P : ℚ[X], ∀ b : aux_sym_9152 δ, aeval b.1 P = x b := by
  classical
  obtain ⟨P, k⟩ := AuxNs5964.aux_decl_478 (minpoly ℚ δ) (fun a => if m : a ∈ aux_sym_9152 δ then x ⟨a, m⟩ else 0) fun σ a m => by
    rw [dif_pos (aux_sym_6506.2 m), dif_pos (aux_sym_6506.2 (AuxNs5964.aux_decl_216 σ m))]; exact h σ _ _ rfl
  exact ⟨P, fun b => (k b (aux_sym_6506.1 b.2)).trans (dif_pos b.2)⟩
theorem aux_sym_2757 (h : AuxNs5964.aux_sym_2031 3 δ 1) : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (l : aux_sym_9152 δ → V), Function.Injective l ∧
    ∀ a b d : aux_sym_9152 δ, d.1 = a * b → l d = l a + l b := by
  obtain ⟨v, o⟩ := AuxNs5964.aux_lem_19754 Nat.prime_three
  have k := fun b : aux_sym_9152 δ => AuxNs5964.AuxNs895.aux_sym_3679 v o h (aux_sym_6506.1 b.2)
  haveI : IsMulTorsionFree (AuxNs5964.AuxNs895.Γ v) := ⟨fun m m0 x y e => div_eq_one.1 (Subtype.ext (AuxNs5964.AuxNs895.aux_sym_6746 v m0 _ (x / y).2
    (congrArg Subtype.val ((div_pow x y m).trans (div_eq_one.2 e)))))⟩
  let u : aux_sym_9152 δ → Additive (AuxNs5964.AuxNs895.Γ v) := fun b => .ofMul ⟨.mk0 b fun e => by simpa [e] using AuxNs5964.AuxNs895.aux_sym_7407 v (k b), k b⟩
  exact ⟨_, _, inferInstance, fun b => DivisibleHull.coeAddMonoidHom _ (u b), fun a b e => Subtype.ext
    (congrArg (fun x => x.toMul.1.1) (DivisibleHull.coe_injective e)), fun a b d e =>
      (congrArg _ (show u d = u a + u b from congrArg Additive.ofMul (Subtype.ext (Units.ext e)))).trans (map_add _ _ _)⟩
def submonoidComplexComapDef (δ : aux_sym_5046 n ℚ) : Submonoid (aux_sym_5046 n ℚ) := (⨅ b : aux_sym_9152 δ, (integralClosure ℤ ℂ).toSubmonoid.comap (aeval (R := ℚ) b.1)).map (aeval δ)
theorem aux_sym_5163 {P : ℚ[X]} {F : ℕ} (h : ∀ b : aux_sym_9152 δ, IsIntegral ℤ (F * aeval b.1 P)) : (F : ℚ) • aeval δ P ∈ submonoidComplexComapDef δ :=
  ⟨(F : ℚ) • P, Submonoid.mem_iInf.2 fun b => by
    rw [Submonoid.mem_comap, map_smul, Rat.smul_def, Rat.cast_natCast]; exact h b, map_smul _ _ _⟩
variable (s : (minpoly ℚ δ).Separable)
include s
theorem aux_decl_984 (P : ℂ[X]) (h : ∀ b ∈ aux_sym_9152 δ, P.eval b = 0) : aeval (AuxNs6498.aux_decl_38 δ) P = 0 :=
  aeval_eq_zero_of_dvd_aeval_eq_zero (AuxNs5964.AuxNs895.aux_lem_13051 s fun b m => h b (aux_sym_6506.2 m)) (by
    rw [alg_hom_complex_eq_of_poly_lem_3, minpoly.aeval]; exact Matrix.map_zero _ Rat.cast_zero)
theorem aux_sym_303 {x : aux_sym_9152 δ → ℂ} (h : aux_sym_6671.aux_sym_8015.Eqv x) (z : ∀ b, x b ≠ 0) {P : ℚ[X]} (k : ∀ b : aux_sym_9152 δ, aeval b.1 P = x b) :
    ∃ (u : (aux_sym_5046 n ℚ)ˣ) (P' : ℚ[X]), u.1 = aeval δ P ∧ u⁻¹.1 = aeval δ P' ∧ ∀ b : aux_sym_9152 δ, aeval b.1 P' = (x b)⁻¹ := by
  obtain ⟨P', k'⟩ := aux_sym_6831 (x := fun b => (x b)⁻¹) fun σ a b e => by rw [map_inv₀, h σ a b e]
  have : aeval δ P * aeval δ P' = 1 := by
    rw [← map_mul, ← map_one (aeval (R := ℚ) δ), ← sub_eq_zero, ← map_sub]
    refine Matrix.map_injective Rat.cast_injective (((alg_hom_complex_eq_of_poly_lem_3 _).symm.trans (aux_decl_984 s _ fun b m => ?_)).trans (Matrix.map_zero _ Rat.cast_zero).symm)
    rw [eval_map_algebraMap, map_sub, map_mul, k ⟨b, m⟩, k' ⟨b, m⟩, map_one, mul_inv_cancel₀ (z _), sub_self]
  exact ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, P', rfl, rfl, k'⟩
omit s
theorem small (n : ℕ) : ∃ c : ℕ, ∀ (p m B Q : ℕ) (δ : aux_sym_5046 n ℚ), (minpoly ℚ δ).Separable → AuxNs5964.aux_sym_2031 3 δ 1 → 0 < m → 0 < B → 2 ≤ Q →
    (∀ b ∈ aux_sym_9152 δ, ‖b‖ = 1 ∧ IsIntegral ℤ (m * b)) → (∀ (s : Finset ℕ) (x : ℕ → (aux_sym_5046 n ℚ)ˣ) (F : ℕ → ℕ),
      (∀ i ∈ s, (∃ P, AuxNs5964.polyComplexAevalDef_2 (aux_sym_638 δ) P ∧ (x i).1 = aeval δ P) ∧ (F i : ℚ) • (x i).1 ∈ submonoidComplexComapDef δ ∧ (F i : ℚ) • (x i)⁻¹.1 ∈ submonoidComplexComapDef δ) → B < s.card →
      ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∀ q : auxDef_9580 p, ¬ q.1.1 ∣ F i * F j → aux_sym_2031 q 1 (aux_sym_7971 p ((x i)⁻¹ * x j)).1) →
    ∃ F Δ : ℕ, 0 < F ∧ F.Coprime Q ∧ F ≤ (Q * B * m) ^ c ∧ 0 < Δ ∧ Δ ≤ (Q * B * m) ^ c ∧
      ∀ q : auxDef_9580 p, ¬ q.1.1 ∣ F → ∀ o ∈ submonoidComplexComapDef δ, aux_sym_2031 q 1 ((Δ : aux_sym_1633 p) • aux_sym_4055 p o) := by
  obtain ⟨c, aux_sym_425⟩ := aux_sym_6671.aux_sym_8015.aux_sym_425 aux_decl_371 n
  refine ⟨((2 * c + 3) * c * 2 + 1) * (n * n + 1), fun p m B Q δ s aux_sym_10146 m0 aux_sym_9577 aux_sym_6486 h cn => ?_⟩
  obtain ⟨V, _, _, l, l1, aux_sym_1247⟩ := aux_sym_2757 aux_sym_10146
  have aux_sym_2847 : (aux_sym_9152 δ).card ≤ n := (Set.ncard_eq_toFinset_card _ _).symm.trans_le ((ncard_rootSet_le _ _).trans
    ((natDegree_le_of_dvd δ.minpoly_dvd_charpoly δ.charpoly_monic.ne_zero).trans_eq (δ.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n))))
  have hR := fun (σ : ℂ ≃+* ℂ) b (m : b ∈ aux_sym_9152 δ) => aux_sym_6506.2 (AuxNs5964.aux_decl_216 σ (aux_sym_6506.1 m))
  obtain ⟨θ, F, f⟩ := aux_sym_425 _ m V l aux_sym_2847 hR m0 h l1 aux_sym_1247
  have aux_sym_619 : ∀ i, 2 ≤ Q * (i + 1) := fun i => aux_sym_6486.trans (Nat.le_mul_of_pos_right _ i.succ_pos)
  choose f1 f2 aux_sym_2616 aux_sym_9157 aux_sym_3991 aux_sym_2362 aux_sym_6272 using fun i => f _ (aux_sym_619 i)
  choose P hP using fun i => aux_sym_6831 (aux_sym_9157 i)
  choose x P' x1 aux_sym_9368 aux_sym_9616 using fun i => aux_sym_303 s (aux_sym_9157 i) (fun b => (aux_sym_2362 i b).1) (hP i)
  let r := fun i j => ∃ b b', b ≠ b' ∧ θ (Q * (i + 1)) b * θ (Q * (j + 1)) b' = θ (Q * (i + 1)) b' * θ (Q * (j + 1)) b
  obtain ⟨i, aux_sym_3, j, aux_sym_4182, aux_sym_10648, k⟩ : ∃ i ∈ Finset.range (B * (2 * c + 1) + 1), ∃ j ∈ Finset.range (B * (2 * c + 1) + 1), ¬ r i j ∧
      ∀ q : auxDef_9580 p, ¬ q.1.1 ∣ F (Q * (i + 1)) * F (Q * (j + 1)) → aux_sym_2031 q 1 (aux_sym_7971 p ((x i)⁻¹ * x j)).1 := by_contra fun no => by
    have d : ∀ j, {i | r i j}.encard ≤ c := fun j => (aux_sym_6272 j).trans' (Set.encard_le_encard_of_injOn (f := fun i => Q * (i + 1))
      (fun i m => ⟨aux_sym_619 i, m⟩) fun _ _ _ _ e => Nat.succ_injective (Nat.eq_of_mul_eq_mul_left (by omega) e))
    have := aux_sym_6671.aux_sym_8015.aux_lem_150 (Finset.range (B * (2 * c + 1) + 1)) r (B := B) (fun t aux_sym_7758 l =>
      let ⟨i, a, j, b, c, d⟩ := cn t x _ (fun i _ => ⟨⟨_, fun a m => ⟨(hP i ⟨a, aux_sym_6506.2 m⟩).trans_ne (aux_sym_2362 i _).1, fun b m' m'' =>
        (hP i ⟨_, aux_sym_6506.2 m''⟩).trans ((aux_sym_3991 i ⟨a, aux_sym_6506.2 m⟩ ⟨b, aux_sym_6506.2 m'⟩ _ rfl).trans (by rw [← hP, ← hP]))⟩, x1 i⟩,
        x1 i ▸ aux_sym_5163 fun b => ((aux_sym_2362 i b).2 _ (.inl (hP i b))).1, aux_sym_9368 i ▸ aux_sym_5163 fun b => ((aux_sym_2362 i b).2 _ (.inr (aux_sym_9616 i b))).1⟩) l
      ⟨i, a, j, b, c, by_contra fun aux_sym_10648 => no ⟨i, aux_sym_7758 a, j, aux_sym_7758 b, aux_sym_10648, d⟩⟩) fun j _ => ⟨(d j).trans' (Set.encard_le_encard fun _ m => m.2),
        (d j).trans' (Set.encard_le_encard fun _ ⟨_, b, b', a, e⟩ => ⟨b', b, a.symm, by rw [mul_comm, e, mul_comm]⟩)⟩
    rw [Finset.card_range] at this
    omega
  have aux_sym_5471 : 2 ≤ Q * B * m := aux_sym_6486.trans ((Nat.le_mul_of_pos_right _ aux_sym_9577).trans (Nat.le_mul_of_pos_right _ m0))
  have aux_sym_2926 : ∀ i ∈ Finset.range (B * (2 * c + 1) + 1), (Q * (i + 1) * m) ^ c ≤ (Q * B * m) ^ ((2 * c + 3) * c) := fun i aux_sym_3 => by
    rw [pow_mul, pow_succ]
    refine Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul_right _ (Nat.lt_pow_self aux_sym_5471).le)) _
    rw [show (2 * c + 2) * (Q * B * m) = Q * (B * (2 * c + 1) + B) * m by ring]
    have := Finset.mem_range.1 aux_sym_3
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  generalize Q * B * m = Y at aux_sym_5471 aux_sym_2926
  have aux_sym_6754 : (1 : ℝ) ≤ Y := by exact_mod_cast one_le_two.trans aux_sym_5471
  have e : ∀ b : aux_sym_9152 δ, ((((F (Q * (i + 1)) * F (Q * (j + 1)) : ℕ) : ℚ) • (P' i * P j)).map (algebraMap ℚ ℂ)).eval b.1 =
      F (Q * (i + 1)) * (θ (Q * (i + 1)) b)⁻¹ * (F (Q * (j + 1)) * θ (Q * (j + 1)) b) := fun b => by
    rw [eval_map_algebraMap, map_smul, map_mul, aux_sym_9616, hP, Rat.smul_def, Rat.cast_natCast, Nat.cast_mul, mul_mul_mul_comm]
  obtain ⟨Δ, d0, d1, d2⟩ := aux_sym_6671.aux_sym_8015.aux_sym_8326 hR aux_decl_371 (Z := Y ^ ((2 * c + 3) * c * 2)) (one_le_pow₀ aux_sym_6754) aux_sym_2847 (aux_decl_984 s)
    (x := (((F (Q * (i + 1)) * F (Q * (j + 1)) : ℕ) : ℚ) • (P' i * P j)).map (algebraMap ℚ ℂ))
    (fun σ a b e => by simp only [eval_map_algebraMap]; rw [AuxNs5964.aux_sym_5461, e]) (fun a b k => by_contra fun ne => aux_sym_10648 ⟨a, b, ne, by
      have k := (e a).symm.trans (k.trans (e b))
      have := (aux_sym_2362 i a).1; have := (aux_sym_2362 i b).1; have := Nat.cast_ne_zero (R := ℂ).2 (f1 i).ne'; have := Nat.cast_ne_zero (R := ℂ).2 (f1 j).ne'
      field_simp at k
      linear_combination -k⟩) fun b m => by
      obtain ⟨a1, a2⟩ := (aux_sym_2362 i ⟨b, m⟩).2 _ (.inr rfl)
      obtain ⟨aux_sym_8407, aux_sym_6691⟩ := (aux_sym_2362 j ⟨b, m⟩).2 _ (.inl rfl)
      rw [e ⟨b, m⟩, norm_mul, pow_mul, pow_two]
      exact ⟨a1.mul aux_sym_8407, mul_le_mul (a2.trans (by exact_mod_cast aux_sym_2926 i aux_sym_3)) (aux_sym_6691.trans (by exact_mod_cast aux_sym_2926 j aux_sym_4182)) (norm_nonneg _) (by positivity)⟩
  refine ⟨_, Δ, mul_pos (f1 i) (f1 j), (f2 i).coprime_mul_right_right.mul_left (f2 j).coprime_mul_right_right,
    (Nat.mul_le_mul ((aux_sym_2616 i).trans (aux_sym_2926 i aux_sym_3)) ((aux_sym_2616 j).trans (aux_sym_2926 j aux_sym_4182))).trans ((pow_add _ _ _).symm.trans_le
      (Nat.pow_le_pow_right (by omega) (le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))), d0, ?_, ?_⟩
  · refine (show Δ ≤ (2 * Y ^ ((2 * c + 3) * c * 2)) ^ (n * n) by exact_mod_cast d1).trans ?_
    rw [pow_mul _ (_ + 1), pow_succ' Y]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ aux_sym_5471) _).trans (Nat.pow_le_pow_right (by positivity) (Nat.le_succ _))
  rintro q hq _ ⟨y, hy, rfl⟩
  obtain ⟨d, A, -, a, b⟩ := aux_lem_29426 {q} one_pos (α := ((x i)⁻¹ * x j).1) (by rintro _ rfl; rw [Nat.cast_one, norm_one]; exact k _ hq)
  rw [Nat.cast_one, one_smul, Units.val_mul, x1, aux_sym_9368, ← map_mul] at b
  have := d2 d (y.map (algebraMap ℚ ℂ)) (fun u v => by
    have := congrArg (fun z : ℚ => (z : ℂ)) (congrFun₂ b u v)
    simp only [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, aux_sym_3395, Matrix.map_apply, Rat.cast_intCast] at this
    rw [alg_hom_complex_eq_of_poly_lem_3, map_smul, AuxNs6498.aux_decl_38, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, mul_left_comm, this, Rat.cast_natCast]
    exact (isIntegral_natCast _).mul (isIntegral_intCast _)) fun b m => eval_map_algebraMap y b ▸ Submonoid.mem_iInf.1 hy ⟨b, m⟩
  choose Z aux_sym_5944 using fun u v => eq_of_complex_lem_528 (a := Δ * ((d ^ (aux_sym_9152 δ).card : ℕ) * aeval δ y u v)) (by
    convert this u v using 1
    rw [alg_hom_complex_eq_of_poly_lem_3, AuxNs6498.aux_decl_38, Matrix.map_apply]; push_cast; ring)
  exact aux_lem_16006 (fun k => a q rfl (q.1.2.dvd_of_dvd_pow k)) ⟨.of Z, Matrix.ext aux_sym_5944⟩
theorem aux_sym_7610 {η : aux_sym_5046 n (aux_sym_1633 p)} {f : ℕ} (s : (minpoly ℚ δ).Separable) (aux_sym_10146 : AuxNs5964.aux_sym_2031 3 δ 1) (aux_sym_1305 : 0 < f) (h : Commute η (aux_sym_4055 p δ ^ f))
    {x : aux_sym_5046 n ℚ} (m : x ∈ Algebra.adjoin ℚ {δ}) : Commute η (aux_sym_4055 p x) := by
  have k : Commute η (aux_sym_4055 p δ) := Matrix.ext fun a b => funext fun q => by
    let Q : MvPolynomial (Fin n × Fin n) ℚ_[q.1.1] := ∑ k, (.C (η a k q) * .X (k, b) - .X (a, k) * .C (η k b q))
    have : ∀ y : aux_sym_5046 n ℚ, MvPolynomial.eval (fun i => (y i.1 i.2 : ℚ_[q.1.1])) Q = 0 ↔ (η * aux_sym_4055 p y) a b q = (aux_sym_4055 p y * η) a b q := fun y => by
      simp [Q, mul_apply, aux_sym_4055, sub_eq_zero]
    exact (this _).1 (pow_one δ ▸ AuxNs5964.AuxNs895.aux_decl_443 n f δ _ Q aux_sym_1305 s aux_sym_10146 (fun j => (this _).2 (by
      rw [aux_eq_lem_15127, pow_mul, (h.pow_right j).eq])) 1)
  induction m using Algebra.adjoin_induction with
  | mem x m => exact m ▸ k
  | algebraMap r => exact (show aux_sym_4055 p (algebraMap _ _ r) = algebraMap _ _ (aux_sym_7115 p r) from diagonal_map (map_zero (aux_sym_7115 p))) ▸
      (Algebra.commutes _ _).symm
  | add x y _ _ a b => rw [aux_eq_lem_4272, map_add]; exact a.add_right b
  | mul x y _ _ a b => exact aux_eq_lem_7517 x y ▸ a.mul_right b
theorem aux_lem_29405 (aux_sym_4293 : primeDef_117 fun e c => aux_sym_10149 e c) (red : auxDef_12687) (aux_sym_9570 : auxDef_4023) (aut : AuxNs5964.detNormAevalDef) : auxDef_4012 := fun r₀ c₁ aux_sym_6612 _ D C g₀ aux_sym_10991 => by
  obtain ⟨c2, -, red⟩ := red D C g₀ aux_sym_10991
  obtain ⟨aux_sym_10146, -, aux_sym_9570⟩ := aux_sym_9570 D C g₀ aux_sym_10991
  obtain ⟨aux_sym_10046, -, aux_sym_4293⟩ := aux_sym_4293 D C g₀ aux_sym_10991
  obtain ⟨aux_sym_4544, aux_sym_10448⟩ := small D.n
  refine ⟨c2 + aux_sym_10146 + aux_sym_10046 + 3 + c₁ + (1 + aux_sym_10046 + c₁) * (aux_sym_4544 + (aux_sym_4544 + 1) * aux_sym_4544), by omega, fun p hp e eg hc P b γ u E f x W 𝔱 δ₀ δ bs mk aux_sym_6587 aux_sym_3262 => ?_⟩
  have h3 : 3 < p := by omega
  replace aux_sym_9570 := (aux_sym_9570 p e eg (by omega)).2
  replace aux_sym_4293 := aux_sym_4293 p e eg (by omega)
  obtain ⟨aux_sym_1305, -, hδ, h_step_25467, ⟨N, -, h_step_21741⟩, ⟨-, -, A, -, dA, -⟩, h_step_28898, fr⟩ := aux_sym_3262.frob
  have aux_sym_2187 : ∀ M, 0 < M → M.Coprime p → AuxNs34 p (3 * M) := fun M a b => ⟨by omega, dvd_mul_right _ _, (K.aux_sym_10146 h3).mul_left b⟩
  obtain ⟨w, lw⟩ := K.aux_decl_25 hp.out (fun M => aux_sym_4055 p (aux_sym_3395 (W (3 * M)).1)) fun M M' a b c => aux_lem_1067 hp.out fun i j => (Int.natCast_dvd_natCast.2
    (dvd_mul_left M 3)).trans ((aux_sym_3262.aux_sym_6375 _ (aux_sym_2187 M (Nat.pos_of_dvd_of_pos c a) (b.coprime_dvd_left c))).2 _ (aux_sym_2187 M' a b) (mul_dvd_mul_left 3 c) i j)
  have wK := K.aux_mem_lem_1566 h3 fun M a b => ⟨_, (aux_sym_3262.aux_sym_6375 _ (aux_sym_2187 M a b)).1, lw M a b⟩
  replace lw : ∀ M, AuxNs34 p M → normDef_41 M (aux_sym_4055 p (aux_sym_3395 (W M).1)) w := fun M l => aux_sym_2605.2 fun q =>
    (aux_sym_2605.1 (aux_lem_1067 hp.out ((aux_sym_3262.aux_sym_6375 M l).2 _ (aux_sym_2187 M l.1 l.2.2) (dvd_mul_left _ _))) q).trans (aux_sym_2605.1 (lw M l.1 l.2.2) q)
  obtain ⟨⟨w, rfl⟩, aux_sym_7481⟩ := (aux_sym_9570 _ wK.1).1
  obtain ⟨γ, rfl⟩ := (aux_sym_9570 _ bs.2.2.2.1.1).1.1
  have aux_sym_1254 := aux_lem_16321 wK
  have aux_sym_10146 : AuxNs5964.aux_sym_2031 3 δ 1 := by
    obtain ⟨d, B, a, k⟩ := aux_sym_3262.one 0
    obtain ⟨-, -, aux_sym_3055, aux_sym_2416, -⟩ := C.wf _ _ _ _ mk
    simp only [zero_add, pow_one] at k
    choose Z aux_sym_5944 using fun i j => dvd_sub (aux_sym_3055 i j) (aux_sym_2416 3 _ (by omega) (dvd_mul_right 3 r₀) i j)
    generalize u (3 * r₀) = v at *
    generalize W (3 * r₀) = V at *
    have z : v - 1 = (3 : ℤ) • of Z := Matrix.ext fun i j => (by simp : _ = _).trans (aux_sym_5944 i j)
    refine ⟨d, V⁻¹.1 * ((r₀ : ℤ) • B + (d : ℤ) • ((∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1)), a.coprime_mul_right_right, ?_⟩
    rw [eq_add_of_sub_eq (geom_sum_mul v c₁).symm, z, mul_smul_comm, add_mul, one_mul, smul_mul_assoc] at k
    generalize (∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1 = Y at k
    rw [aux_eq_lem_7136, ← mul_smul_comm]
    refine ((aux_sym_255 (Int.castRingHom ℚ) V).inv_mul_cancel_left _).symm.trans (congrArg (aux_sym_3395 V⁻¹.1 * ·) (show aux_sym_3395 V.1 * _ = _ from ?_))
    rw [mul_smul_comm, mul_sub, mul_one]
    generalize aux_sym_3395 V.1 * δ = T at k
    ext i j
    have := congrFun₂ k i j
    simp only [aux_sym_3395, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul] at this ⊢
    push_cast at this ⊢
    linear_combination this
  obtain ⟨-, s, n1, mp⟩ := aut D x aux_sym_3262.tor.1.1 δ hδ.1 h_step_21741.2.1 (aux_lem_19745 aux_sym_3262.tor.1.2.2 h_step_25467)
  have fr : w.1 * aux_sym_4055 p δ ^ f = γ.1 ^ (c₁ * f) * w.1 := eq_of_prime_lem_114 hp.out h3 fun M l => aux_sym_2605.2 fun q => by
    have i := aux_lem_16006 (q := q) (N := 1) (fun k => q.2 ((Nat.prime_dvd_prime_iff_eq q.1.2 hp.out).1 (q.1.2.dvd_of_dvd_pow k)))
      ⟨A, by rwa [Nat.cast_one, one_smul]⟩
    have k := aux_sym_2605.1 (of_prime_lem_86 hp.out (fr M l)) q
    rw [aux_eq_lem_7517, aux_eq_lem_7136, aux_eq_lem_7517, aux_eq_lem_5619, aux_eq_lem_15127, aux_eq_lem_15127] at k
    rw [Nat.cast_one, one_smul, aux_eq_lem_15127] at i
    have a := aux_sym_2605.1 (lw M l) q
    exact ((a.symm.aux_sym_828 (aux_lem_8454 (norm_nonneg _)) (norm_nonneg _) (aux_sym_5111.1 aux_sym_1254 q).1 i).trans k).trans (((aux_sym_2605.1 (aux_sym_6587 M l.1 l.2.2) q).aux_lem_67
      (norm_nonneg _) (aux_lem_23385 _) aux_sym_6587.int _).aux_sym_828 a (norm_nonneg _) ((aux_lem_23385 _).pow _) (aux_sym_5111.1 aux_sym_1254 q).1)
  have cm : ∀ y : (aux_sym_5046 D.n ℚ)ˣ, y.1 ∈ Algebra.adjoin ℚ {δ} → ∀ η, η = 1 ∨ aux_sym_4529 e γ 1 η → Commute (w⁻¹ * η * w) (aux_sym_7971 p y) := fun y m η c =>
    Units.ext (aux_sym_7610 s aux_sym_10146 aux_sym_1305 (by
      rw [← w.inv_mul_cancel_left (_ ^ f), fr, ← mul_assoc]
      exact Commute.units_val (((c.elim (· ▸ .one_left _) (·.2.1)).pow_right (c₁ * f)).map (MulAut.conj w⁻¹))) m)
  have aux_sym_5344 : (1 : U D.n p).1 ∈ aux_sym_2902 D p ∧ aux_sym_22 P (P.aux_decl_212 (1 : U D.n p).1) ∧ Commute γ 1 := by
    obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact ⟨K.aux_mem_lem_1902 K.aux_lem_10156, (aux_eq_lem_9541 (P := P)).symm ▸ ((red p e eg (by omega)).1 P ok).1, .one_right _⟩
  have aux_sym_9569 : ∀ {i j}, i ≤ j → p ^ i ≤ p ^ j := Nat.pow_le_pow_right hp.out.pos
  refine ⟨fun _ => ⟨δ, Algebra.self_mem_adjoin_singleton _ _, Algebra.self_mem_adjoin_singleton _ _, hδ, ?_, p ^ c₁, aux_sym_9569 (by omega),
    pow_pos hp.out.pos _, Nat.cast_pow (α := ℚ) p c₁ ▸ h_step_28898⟩, fun N₁ g lv hg dg aux_sym_10248 => (Set.encard_le_encard ?_).trans
    ((aux_sym_1032 aux_sym_4293 aux_sym_7481 aux_sym_1254 bs aux_sym_5344 (aux_sym_1254.pow 0) aux_sym_6587 lw (· ∈ Algebra.adjoin ℚ {δ}) (fun y _ => cm y) lv hg (Commute.one_right _) dg aux_sym_10248).trans
      (Nat.cast_le.2 (by rw [one_mul]; exact aux_sym_9569 (by omega))))⟩
  swap
  · exact fun _ ⟨s, a, d, b, c⟩ => ⟨s, d, b, a, c⟩
  have iR : ∀ b ∈ aux_sym_9152 δ, ‖b‖ = 1 ∧ IsIntegral ℤ ((p ^ c₁ : ℕ) * b) := fun b m => ⟨n1 b (aux_sym_6506.1 m), by
    have := AuxNs5964.aux_lem_24688 (P := (p : ℚ) ^ c₁ • X) (aux_sym_6506.1 m) (by rwa [map_smul, aeval_X])
    rwa [map_smul, aeval_X, Rat.smul_def, Rat.cast_pow, Rat.cast_natCast, ← Nat.cast_pow] at this⟩
  obtain ⟨N₁, n0, hN⟩ := AuxNs5964.den s
  replace aux_sym_10448 := fun Q aux_sym_6486 => aux_sym_10448 p _ ((1 * p) ^ aux_sym_10046) Q δ s aux_sym_10146 (pow_pos hp.out.pos c₁) (by positivity) aux_sym_6486 iR fun t y F a l => by
    obtain ⟨i, aux_sym_3, j, aux_sym_4182, ne, k⟩ := aux_sym_10088 aux_sym_4293 aux_sym_7481 aux_sym_1254 (g := w) (N₁ := N₁) ⟨⟨b, bs⟩, aux_sym_5344, aux_sym_7481, ((aux_lem_11155 (α := 1) (aux_lem_25016 (K.aux_lem_3587 n0))).mul aux_sym_1254).aux_decl_157
      (by rw [map_one, one_mul]), fun q => (aux_sym_5111.1 ((aux_sym_1254.aux_decl_130.mul (aux_lem_16321 bs.2.2.2.1)).mul aux_sym_1254) q).1, (aux_sym_1254.aux_decl_130.mul aux_sym_1254).aux_decl_157 (by rw [mul_one])⟩ (submonoidComplexComapDef δ)
      (by rintro _ ⟨y, hy, rfl⟩; exact (hN y fun b m => Submonoid.mem_iInf.1 hy ⟨b, aux_sym_6506.2 m⟩).imp fun _ => Eq.symm) t y F (fun i m =>
        let ⟨⟨P, a, b⟩, c⟩ := a i m; ⟨b ▸ (mp P a).1.2.2.1, cm _ (b ▸ aeval_mem_adjoin_singleton _ _), c⟩) l
    exact ⟨i, aux_sym_3, j, aux_sym_4182, ne, fun q a => (by group : w⁻¹ * (w * aux_sym_7971 p ((y i)⁻¹ * y j) * w⁻¹) * w = aux_sym_7971 p ((y i)⁻¹ * y j)) ▸ (k q a).1⟩
  obtain ⟨F, Δ, a1, -, a2, a3, aux_sym_6438, aux_sym_6135⟩ := aux_sym_10448 p (by omega)
  obtain ⟨F', Δ', -, aux_sym_8407, -, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ := aux_sym_10448 (p * F) (by nlinarith)
  have k : ∀ o ∈ submonoidComplexComapDef δ, ∃ j, ∀ i, ∃ A, aux_sym_3395 A = ((Δ * Δ' * p ^ (j + i) : ℕ) : ℚ) • o := fun o m => by
    obtain ⟨j, A, k⟩ := aux_lem_19064 (p := p) (α := ((Δ * Δ' : ℕ) : ℚ) • o) (β := 0) one_pos (by
      rw [aux_eq_lem_4272 0, map_zero, aux_eq_lem_9471, Nat.cast_mul]
      refine aux_iff_lem_186.2 fun q => ?_
      by_cases c : q.1.1 ∣ F
      · rw [mul_smul]
        exact ((aux_sym_8780 a3).2 (aux_sym_7089 q (fun c' => q.1.2.not_dvd_one (aux_sym_8407.gcd_eq_one ▸ Nat.dvd_gcd c' (c.mul_left p))) o m)).mono
          ((mul_one _).trans_le (aux_sym_10707 q _))
      · rw [mul_comm, mul_smul]
        exact ((aux_sym_8780 aux_sym_5404).2 (aux_sym_6135 q c o m)).mono ((mul_one _).trans_le (aux_sym_10707 q _)))
    rw [sub_zero, Nat.cast_one, one_smul] at k
    exact ⟨j, fun i => ⟨_, (aux_sym_7850 (p ^ i) A).trans (by rw [← k, smul_smul, smul_smul]; congr 1; push_cast; ring)⟩⟩
  obtain ⟨y, P', aux_sym_2778, y2, h_step_28263⟩ := aux_sym_303 s (x := (·.1)) (P := X) (fun _ _ _ => id)
    (fun b => norm_ne_zero_iff.1 ((iR b b.2).1 ▸ one_ne_zero)) fun _ => aeval_X _
  obtain ⟨j, aux_sym_5336⟩ := k _ (aux_sym_5163 (P := X) fun b => (aeval_X (R := ℚ) b.1).symm ▸ (iR b b.2).2)
  obtain ⟨j', aux_sym_5555⟩ := k _ (aux_sym_5163 (P := P') fun b => by
    rw [h_step_28263, Complex.inv_eq_conj (iR b b.2).1]; exact (iR _ (aux_sym_6506.2 (AuxNs5964.aux_decl_216 starRingAut (aux_sym_6506.1 b.2)))).2)
  obtain ⟨A, aux_sym_5336⟩ := aux_sym_5336 j'
  obtain ⟨B, aux_sym_5555⟩ := aux_sym_5555 j
  rw [← y2, coe_units_inv, aux_sym_2778, add_comm] at aux_sym_5555
  rw [aeval_X, smul_smul, ← Nat.cast_mul, mul_assoc, ← pow_add] at aux_sym_5336 aux_sym_5555
  refine ⟨Δ * Δ', ?_, _, by positivity, h_step_21741.2.1, A, B, aux_sym_5336, aux_sym_5555⟩
  rw [show p * F * (1 * p) ^ aux_sym_10046 * p ^ c₁ = F * p ^ (1 + aux_sym_10046 + c₁) by ring] at aux_sym_9087
  rw [show p * (1 * p) ^ aux_sym_10046 * p ^ c₁ = p ^ (1 + aux_sym_10046 + c₁) by ring] at a2 aux_sym_6438
  refine (Nat.mul_le_mul aux_sym_6438 (aux_sym_9087.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ a2) _))).trans ?_
  rw [← pow_succ, ← pow_mul _ (aux_sym_4544 + 1), ← pow_add, ← pow_mul]
  exact aux_sym_9569 (by omega)
variable (aux_sym_3555 : aux_sym_9078.auxDef_12687) (aux_sym_1247 : aux_sym_9078.AuxNs459) (aux_sym_7098 : aux_sym_9078.aux_sym_9301) (aux_sym_4813 : aux_sym_9078.aux_sym_7618) (grp : auxDef_14198) (red : auxDef_12687) (rat : auxDef_4220) (aux_sym_7314 : auxDef_6781) (aux_sym_6291 : finsetCardDef_72) (aux_sym_9570 : auxDef_4023)
include aux_sym_3555 aux_sym_1247 aux_sym_7098 aux_sym_4813 grp red rat aux_sym_7314 aux_sym_6291 aux_sym_9570
theorem aux_sym_8841 (aux_sym_4751 : auxDef_10135) (aux_sym_499 : polyFinrankDef_3) : auxDef_4563 :=
  aux_lem_5876 (aux_sym_4293 grp red rat aux_sym_6291 (aux_sym_922 grp red rat aux_sym_7314) (aux_sym_2928 aux_sym_3555 aux_sym_1247 aux_sym_7098 aux_sym_4813)) grp red aux_sym_9570 aux_sym_4751 (aux_sym_5612 aux_sym_499)
theorem aux_lem_3038 (aut : AuxNs5964.detNormAevalDef) : auxDef_4012 := aux_lem_29405 (aux_sym_4293 grp red rat aux_sym_6291 (aux_sym_922 grp red rat aux_sym_7314) (aux_sym_2928 aux_sym_3555 aux_sym_1247 aux_sym_7098 aux_sym_4813)) red aux_sym_9570 aut

end aux_sym_6671.aux_sym_4504.aux_sym_8015
