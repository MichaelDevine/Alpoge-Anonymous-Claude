import Proofs.Polynomial.PolyMatrixTraceEq5
import Proofs.Galois.GaloisIntermediateFieldNumberField53

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_6671.aux_sym_10769.K
open Matrix Polynomial aux_sym_6671.L
open Lie (aux_sym_1028 AuxNs120)
open NormedSpace (exp)
open AuxNs2111 (aux_sym_7951 aux_sym_7954)
open AuxNs5964 (aux_sym_34 One)
variable {D : AuxStruct54} {μ : aux_sym_3583 D.n ℂ} {n k d : ℕ} {R : aux_sym_5046 d (aux_sym_7951 D.n ℂ)} {aux_sym_2682 : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_5046 d ℂ} {P P' W W' : aux_sym_5046 D.n ℂ}

def aux_sym_5955 (R : aux_sym_5046 d (aux_sym_7951 n ℂ)) (g : aux_sym_5046 n ℂ) : ℕ ⊕ ℕ → ℂ := Sum.elim (fun j => (g ^ j).trace) fun j => (R.map (aux_sym_4538 · g) ^ j).trace
def aux_sym_3475 (J : Fin d → Fin k → Fin n) : ℕ ⊕ ℕ → MvPolynomial (Fin n) ℂ :=
  Sum.elim (fun j => ∑ i, .X i ^ j) fun j => ∑ s, (∏ l, .X (J s l)) ^ j
def rel (T : Set (Fin n → ℤ)) : Ideal (MvPolynomial (Fin n) ℂ) :=
  .span {f | ∃ m m' : Fin n → ℕ, (fun i => (m i : ℤ) - m' i) ∈ T ∧ f = ∏ i, .X i ^ m i - ∏ i, .X i ^ m' i}
theorem eval_eq_of_mvpoly_complex_lem_11 (R : aux_sym_5046 d (aux_sym_7951 n ℂ)) (F : MvPolynomial (ℕ ⊕ ℕ) ℂ) : ∃ Q, ∀ g, aux_sym_4538 Q g = F.eval (aux_sym_5955 R g) :=
  have k : ∀ {d} (M : aux_sym_5046 d (aux_sym_7951 n ℂ)) g (j : ℕ), aux_sym_4538 (M ^ j).trace g = (M.map (aux_sym_4538 · g) ^ j).trace := fun M g j =>
    (AddMonoidHom.map_trace (MvPolynomial.eval _) _).trans (congrArg trace (map_pow (RingHom.mapMatrix _) M j))
  ⟨F.aeval (Sum.elim (fun j => (of (fun a b => .X (a, b)) ^ j).trace) fun j => (R ^ j).trace), fun g =>
    (MvPolynomial.comp_aeval_apply _ (MvPolynomial.aeval _) F).trans (congrArg (F.eval ·) (funext (Sum.forall.2
      ⟨fun j => (k _ g j).trans (congrArg (fun M : aux_sym_5046 n ℂ => (M ^ j).trace) (Matrix.ext fun _ _ => by simp [aux_sym_4538])), k R g⟩)))⟩
theorem eq_of_matrix_complex_lem_150 {A : aux_sym_5046 n ℂ} {B : aux_sym_5046 d ℂ} {G : Matrix (Fin n) (Fin d) ℂ} (h : A * G = G * B) (z : ℂ) : aux_decl_54 A z * G = G * aux_decl_54 B z := by
  simp only [aux_decl_54, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, eq_of_matrix_complex_lem_37 h, h,
    Matrix.one_mul, Matrix.mul_one]
theorem eq_of_complex_lem_703 (A : aux_sym_5046 n ℂ) (z : ℂ) : aux_decl_54 (-A) z = aux_decl_54 A z⁻¹ := by
  simp only [aux_decl_54, neg_sq, inv_inv, sub_neg_eq_add, ← sub_eq_add_neg, add_right_comm]

section
variable (r : aux_sym_8586 D.L μ k R aux_sym_2682)
include r
theorem aux_eq_lem_13656 : R.map (aux_sym_4538 · 1) = 1 := by simpa only [aux_eq_zero_lem_1359, map_zero, NormedSpace.exp_zero] using r.ex 0
theorem eq_of_complex_lem_371 (m : W ∈ AuxNs2478 D.L) (m' : W' ∈ AuxNs2478 D.L) (w : W * W' = 1) {g : aux_sym_5046 D.n ℂ} (a : g ∈ AuxNs2478 D.L) : aux_sym_5955 R (W' * g * W) = aux_sym_5955 R g := by
  have k : ∀ {d} {W W' : aux_sym_5046 d ℂ}, W * W' = 1 → ∀ g (j : ℕ), ((W' * g * W) ^ j).trace = (g ^ j).trace := fun w g j =>
    (congrArg trace (Units.conj_pow' ⟨_, _, w, mul_eq_one_comm.1 w⟩ g j)).trans
      ((trace_mul_cycle _ _ _).trans (congrArg trace ((congrArg (· * _) w).trans (one_mul _))))
  refine funext (Sum.forall.2 ⟨k w g, fun j => ?_⟩)
  rw [aux_sym_5955, r.mul _ (mul_mem m' a), r.mul _ m']
  exact k ((r.mul _ m _).symm.trans (w ▸ aux_eq_lem_13656 r)) _ j
variable (u : P' * P = 1) {g : aux_sym_3583 D.n ℂ} (m : P * diagonal g * P' ∈ AuxNs2478 D.L)
include u m
theorem aux_sym_7358 : ∃ (S S' : aux_sym_5046 d ℂ) (J : Fin d → Fin k → Fin D.n), S' * S = 1 ∧
    R.map (aux_sym_4538 · (P * diagonal g * P')) = S * diagonal (fun s => ∏ l, g (J s l)) * S' ∧
    ∀ s, MvPolynomial.eval g (aux_sym_3475 J s) = aux_sym_5955 R (P * diagonal g * P') s := by
  obtain ⟨S, S', b, v, e, f⟩ := aux_decl_431 (s := Finset.univ.image fun J : Fin k → Fin D.n => ∏ l, g (J l)) ((r.wt P P' g 0 _ 0 u m
    (aux_eq_zero_lem_1359.trans (map_zero (aux_sym_92 u)).symm) fun J => (eval_prod _ _ _).trans ((Finset.prod_eq_zero (Finset.mem_image_of_mem _
      (Finset.mem_univ J)) (by simp [eval_prod])).trans (by simp))).trans (map_zero aux_sym_2682))
  choose J _ aux_sym_5952 using fun s => Finset.mem_image.1 (f s)
  obtain rfl := funext aux_sym_5952
  refine ⟨S, S', J, v, e, Sum.forall.2 ⟨fun j => ?_, fun j => ?_⟩⟩ <;> simp [aux_sym_5955, aux_sym_3475, e, aux_lem_17953 u, aux_lem_17953 v, trace_sum_eq_lem_12 u, trace_sum_eq_lem_12 v]
theorem aux_sym_7837 {S S' : aux_sym_5046 d ℂ} {J : Fin d → Fin k → Fin D.n} (v : S' * S = 1)
    (e : R.map (aux_sym_4538 · (P * diagonal g * P')) = S * diagonal (fun s => ∏ l, g (J s l)) * S') {w : aux_sym_3583 D.n ℤ} {h : aux_sym_3583 D.n ℂ}
    (a : ad D.L ℂ h = P * diagonal (fun i => (w i : ℂ)) * P') (f : ∀ m m' : Fin D.n → ℕ, ∏ i, g i ^ m i = ∏ i, g i ^ m' i →
      ∏ i, Complex.exp (w i) ^ m i = ∏ i, Complex.exp (w i) ^ m' i) :
    (k : ℂ) ∈ spectrum ℂ (aux_sym_2682 h) ↔ ∃ s, ∏ l, Complex.exp (w (J s l)) = Complex.exp k := by
  have aux_sym_8806 : (fun J : Fin k → Fin D.n => ∑ l, (w (J l) : ℂ)).FactorsThrough fun J => ∏ l, g (J l) := fun J J' e => by
    have := (aux_sym_176 J).trans ((f _ _ ((aux_sym_176 J).symm.trans (e.trans (aux_sym_176 J')))).trans (aux_sym_176 J').symm)
    simp only [← Complex.exp_sum, ← Int.cast_sum] at this ⊢
    rw [complex_exp_injective_lem this]
  obtain ⟨q, hq⟩ := aux_sym_6831 .univ (fun J : Fin k → Fin D.n => ∏ l, g (J l)) 
    (Function.extend (fun J : Fin k → Fin D.n => ∏ l, g (J l)) (fun J => ∑ l, (w (J l) : ℂ)) 0)
  replace hq := fun J => (hq J (Finset.mem_univ J)).trans (aux_sym_8806.extend_apply _ J)
  rw [← r.wt P P' g _ q h u m a hq, e, eq_of_complex_lem_220 v, aux_eq_lem_8622 v]
  simp only [hq, ← Complex.exp_sum, ← Int.cast_sum, ← Int.cast_natCast (R := ℂ) k]
  exact exists_congr fun s => ⟨congrArg _, fun e => congrArg _ (complex_exp_injective_lem e)⟩
theorem aux_sym_110 (a : aux_sym_8878 D.L μ) {N : ℕ} (t : ∀ m m' : Fin D.n → ℕ, (∏ i, g i ^ m i) ^ N = (∏ i, g i ^ m' i) ^ N →
    ∏ i, g i ^ m i = ∏ i, g i ^ m' i) : ∃ J : Fin d → Fin k → Fin D.n,
    (∀ s, MvPolynomial.eval g (aux_sym_3475 J s) = aux_sym_5955 R (P * diagonal g * P') s) ∧ ∀ x : aux_sym_3583 D.n ℂ, (∀ m m' : Fin D.n → ℕ,
      ∏ i, g i ^ m i = ∏ i, g i ^ m' i → ∏ i, x i ^ m i = ∏ i, x i ^ m' i) →
      (∀ s, MvPolynomial.eval x (aux_sym_3475 J s) = aux_sym_5955 R (exp (ad D.L ℂ μ)) s) → ∃ h, aux_sym_8668 (aux_sym_1028 D.L ℂ) μ h ∧ ∀ W W' Q,
        (∀ i, aux_sym_4538 Q (W * ((P * diagonal g * P') ^ N) ^ i * W') = 0) → ∀ z, z ≠ 0 → aux_sym_4538 Q (W * aux_decl_54 (ad D.L ℂ h) z * W') = 0 := by
  obtain ⟨S, S', J, v, e, f⟩ := aux_sym_7358 r u m
  refine ⟨J, f, fun x b c => ?_⟩
  obtain ⟨P₀, h_step_13039, w, u₀, e₀, aux_sym_3055⟩ := matrix_complex_eq_zero_lem_17 a
  have m₀ := complex_exp_mem_lem_3 μ
  rw [e₀, complex_exp_eq_lem_34 u₀] at m₀ c
  obtain ⟨S₀, S₀', J₀, v₀, e₁, f₀⟩ := aux_sym_7358 r u₀ m₀
  obtain ⟨p1, p2⟩ := aux_decl_383 (a := x) (b := fun i => Complex.exp (w i)) fun j => by simpa [aux_sym_3475] using (c (.inl j)).trans (f₀ _).symm
  choose π hπ using p2
  obtain rfl := funext hπ
  have z : ∀ m m' : Fin D.n → ℕ, ∏ i, g i ^ m i = ∏ i, g i ^ m' i → ∑ i, m i * w (π i) = ∑ i, m' i * w (π i) := fun m m' k =>
    complex_exp_injective_lem (by simpa only [Int.cast_sum, Complex.exp_sum, Int.cast_mul, Int.cast_natCast, Complex.exp_nat_mul] using b m m' k)
  obtain ⟨h, aux_sym_8600⟩ := tor u (c := fun i => w (π i)) (aux_sym_9570 m).1 fun i j l k => by
    have := z (Pi.single i 1 + Pi.single j 1) (Pi.single l 1) (by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]; simpa [Pi.single_apply] using k)
    exact_mod_cast (by simpa [add_mul, Finset.sum_add_distrib, Pi.single_apply] using this : w (π i) + w (π j) = w (π l))
  refine ⟨h, r.top.2 h ?_ ?_ ((aux_sym_7837 r u m v e aux_sym_8600.symm b).2 ?_), fun W W' Q k y aux_sym_3129 => ?_⟩
  · rw [aux_sym_8878, ← aux_sym_8600, aux_lem_17953 u]
    exact congrArg (aux_sym_92 u) (funext fun i => by rcases aux_sym_3055 (π i) with e | e | e <;> norm_num [e])
  · rw [← aux_sym_8600, e₀, aux_lem_17953 u, aux_lem_17953 u₀, trace_sum_eq_lem_12 u, trace_sum_eq_lem_12 u₀]
    simpa only [complex_exp_injective_lem.extend_apply, Pi.pow_apply] using p1 (Function.extend (fun i : ℤ => Complex.exp i) (fun i => (i : ℂ) ^ 2) 0)
  · obtain ⟨s, e⟩ := (aux_sym_7837 r u₀ m₀ v₀ e₁ e₀ fun _ _ => id).1 r.top.1
    exact e ▸ (aux_decl_383 (a := fun s => ∏ l, Complex.exp (w (J₀ s l))) (b := fun s => ∏ l, Complex.exp (w (π (J s l)))) fun j => by
      simpa [aux_sym_3475] using (f₀ (.inr j)).trans (c _).symm).2 s
  have : aux_decl_54 (ad D.L ℂ h) y = P * diagonal (fun i => Complex.exp (w (π i) * Complex.log y)) * P' := by
    rw [← aux_sym_8600, show P * _ * P' = aux_sym_92 u fun i => w (π i) from rfl, aux_decl_54, ← map_one (aux_sym_92 u)]
    simp only [← map_pow, ← map_add, ← map_sub, ← map_smul]
    exact congrArg (aux_sym_92 u) (funext fun i => by
      rcases aux_sym_3055 (π i) with e | e | e <;> simp [e, Complex.exp_neg, Complex.exp_log aux_sym_3129] <;> ring)
  rw [this, ← mul_assoc, ← mul_assoc, mul_assoc _ P']
  refine aux_decl_443 (b := g ^ N) (fun m m' k => ?_) fun j => by
    simp only [aux_lem_17953 u] at k; simpa only [mul_assoc, aux_sym_4538] using k j
  simp only [← Complex.exp_nat_mul, ← Complex.exp_sum, ← mul_assoc, ← Finset.sum_mul]
  exact_mod_cast congrArg (fun i : ℤ => Complex.exp (i * Complex.log y)) (z m m' (t m m' (by
    simpa only [← Finset.prod_pow, Pi.pow_apply, pow_right_comm _ N] using k)))
end

def aux_sym_9735 {p : ℕ} [Fact p.Prime] (j : ℚ_[p] →+* ℂ) : aux_sym_5046 n ℤ_[p] →+* aux_sym_5046 n ℂ := (j.comp PadicInt.Coe.ringHom).mapMatrix
theorem aux_lem_29620 {A : Type} [CommRing A] (φ : A →+* ℂ) {L : MatrixSumStruct n} {L' : MatrixSumStruct d} {g : Matrix (Fin d) (Fin n) A}
    (h : ∀ x, g * ad L A x = ad L' A (g *ᵥ x) * g) (x : aux_sym_3583 n ℂ) : g.map φ * ad L ℂ x = ad L' ℂ (g.map φ *ᵥ x) * g.map φ := by
  rw [← Finset.univ_sum_single x, mulVec_sum, sum_eq_of_finset_lem_161, sum_eq_of_finset_lem_161, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_one (x i), ← smul_eq_mul, Pi.single_smul', mulVec_smul, aux_sym_8511, aux_sym_8511, Matrix.mul_smul, Matrix.smul_mul]
  refine congrArg _ (Matrix.ext fun a b => ?_)
  simpa [ad, Matrix.mul_apply, Matrix.sum_apply, Pi.single_apply] using congrArg φ (congrFun₂ (h (Pi.single i 1)) a b)

theorem aeval_eq_lem_122 {σ τ : Type} (x : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (F : MvPolynomial σ ℂ) :
    (F.aeval f).eval x = F.eval fun s => (f s).eval x := MvPolynomial.comp_aeval_apply _ (MvPolynomial.aeval x) F
theorem of_ring_hom_prime_lem_8 {p : ℕ} [Fact p.Prime] (j : ℚ_[p] →+* ℂ) {a : aux_sym_5046 D.n ℤ_[p]} (h : AuxNs120 D.L a) : AuxNs120 D.L (auxDef_268 j a) :=
  show AuxNs120 D.L (aux_sym_9735 j a) from ⟨h.1.map _, aux_lem_29620 _ h.2⟩
theorem aux_sym_799 : auxDef_2986 := fun fin ty aux_sym_4826 tan aux_sym_6313 ex rep inr cls aux_sym_3463 S aux_sym_1707 aux_sym_8012 D aux_sym_10991 r₀ _ r2 y k aux_sym_10448 hk l fl aux_sym_6436 => by
  classical
  obtain ⟨c, r, k₁, aux_sym_6612, f1, aux_sym_1707⟩ := aux_sym_1707 D aux_sym_10991 r₀ r2 y k aux_sym_10448 hk
  obtain ⟨p, h_step_38290, j, θ, ε, -, h1, h2⟩ := aux_sym_8012 D aux_sym_10991 y k hk 1 one_pos
  obtain ⟨-, E, f2, hE⟩ := fin D _ k y hk (p ^ 2) (pow_pos h_step_38290.1.pos 2)
  obtain ⟨ρ, a1, a2⟩ := aux_sym_3463 D _ k y p hk
  obtain ⟨ρ', a3, -⟩ := aux_sym_3463 D _ k y l hk
  have aux_sym_1305 := hk.2.1
  have c0 := aux_lem_2776 ((ex D).2.1 y hk.1).2
  obtain ⟨μ, e, aux_sym_8244, sg⟩ : ∃ μ, ε • Complex.I • aux_sym_135 D.y₀ = μ ∧ aux_sym_8878 D.L μ ∧ (μ = aux_sym_255 D.y₀ ∨ -μ = aux_sym_255 D.y₀) := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    exacts [⟨_, by simp [aux_sym_255], aux_lem_28062 (aux_lem_3554 D.mem), .inr (neg_neg _)⟩, ⟨_, by simp [aux_sym_255], aux_lem_3554 D.mem, .inl rfl⟩]
  rw [e] at h1
  suffices ∃ h, aux_sym_8668 (aux_sym_1028 D.L ℂ) μ h ∧ ∀ Q, (∀ σ a, aux_sym_34 k σ → aux_sym_7954 (S.C D) σ y y a → aux_sym_4538 Q (auxDef_268 aux_sym_6436 a) = 0) → ∀ z, z ≠ 0 →
      aux_sym_4538 Q (aux_decl_54 (ad D.L ℂ h) z) = 0 from let ⟨h, a, b⟩ := this; sg.elim (fun e => ⟨h, c0.trans (e ▸ a), b⟩) fun e =>
    ⟨-h, c0.trans (e ▸ complex_lem_307 a), fun Q q z z0 => by rw [aux_eq_lem_14178, eq_of_complex_lem_703]; exact b Q q _ (inv_ne_zero z0)⟩
  obtain ⟨κ, d, R, aux_sym_2682, aux_sym_5381⟩ := rep D μ aux_sym_8244
  by_contra aux_sym_6568
  choose F aux_sym_5369 aux_sym_4354 using fun τ : Set (Fin D.n → ℤ) × (Fin d → Fin κ → Fin D.n) => show ∃ F : MvPolynomial _ ℂ,
      F.eval (aux_sym_5955 R (exp (ad D.L ℂ μ))) ≠ 0 ∧ (F.aeval (aux_sym_3475 τ.2) ∈ rel τ.1 ∨ ∃ x, (∀ f ∈ rel τ.1, MvPolynomial.eval x f = 0) ∧
        ∀ s, MvPolynomial.eval x (aux_sym_3475 τ.2 s) = aux_sym_5955 R (exp (ad D.L ℂ μ)) s) from by_contra fun z => z ⟨1, by simp, .inr
    (aux_sym_6313 _ _ _ _ (fun _ => rfl) fun F a => by_contra fun b => z ⟨F, b, .inl a⟩)⟩
  obtain ⟨Q, hQ⟩ := eval_eq_of_mvpoly_complex_lem_11 R (∏ τ ∈ (ty D.n c).toFinset ×ˢ .univ, F τ)
  have le : k ≤ k ⊔ k₁ ⊔ E := le_sup_left.trans le_sup_left
  have A : ∀ q (v : aux_sym_7836.AuxNs5604 q), ¬ q ∣ r * p * l → One v (k ⊔ k₁ ⊔ E) → aux_sym_4538 Q (auxDef_268 j (ρ v.σ)) = 0 := fun q v nd o => by
    obtain ⟨e, N, δ, e0, aux_sym_3759, d1, d2, d3, aux_sym_5663⟩ := aux_sym_1707 q v (fun h => nd ((h.mul_right _).mul_right _))
      (o.mono (le_sup_right.trans le_sup_left))
    have fx := (o.mono le).aux_sym_35
    obtain ⟨aux_sym_8407, aux_sym_6691, -, -⟩ := a1 _ fx
    obtain ⟨W, aux_sym_3055, aux_sym_2416⟩ := aux_sym_5663 p j _ (fun h => nd (h ▸ (dvd_mul_left p r).mul_right l)) ((aux_sym_8407 _).2 rfl)
    obtain ⟨V, v1, v2⟩ := aux_sym_5663 l aux_sym_6436 _ (fun h => nd (h ▸ dvd_mul_left l _)) (((a3 _ fx).1 _).2 rfl)
    obtain ⟨-, ⟨W', aux_sym_9490, w⟩, -⟩ := aux_sym_9570 aux_sym_3055
    obtain ⟨v3, ⟨V', -, aux_sym_5719⟩, aux_sym_3314⟩ := aux_sym_9570 v1
    have aux_sym_4826 := aux_sym_4826 _ p j (ρ v.σ) fun a b => (of_prime_lem p).trans (by
      obtain ⟨u, m, c⟩ := (aux_sym_8407 _).2 rfl
      simpa [one_apply] using dvd_add (c 2 a b) (Int.cast_dvd_cast (α := ℤ_[p]) _ _ (hE _ u (o.mono le_sup_right).aux_sym_35 m a b)))
    have m := inr D _ (of_ring_hom_prime_lem_8 j aux_sym_6691) aux_sym_4826
    generalize auxDef_268 j (ρ v.σ) = γ at *
    obtain ⟨P₀, h_step_13039, a, u₀, e₀, aux_sym_5026⟩ := aux_sym_731 (A := aux_decl_38 δ) (d2.map (f := algebraMap ℚ ℂ)) (by
      rw [aeval_map_algebraMap]
      exact (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ _).trans ((congrArg _ (minpoly.aeval ℚ δ)).trans (map_zero _)))
    have a0 : ∀ i, a i ^ e ≠ 0 := fun i => pow_ne_zero _ fun z => spectrum.zero_notMem ℂ d1.1 (e₀ ▸ (aux_eq_lem_8622 u₀ a).ge ⟨i, z⟩)
    have e1 : (W' * γ * W) ^ N = aux_decl_38 δ ^ e := (Units.conj_pow' ⟨_, _, w, mul_eq_one_comm.1 w⟩ γ N).trans
      (show W' * _ * W = _ by rw [mul_assoc, ← aux_sym_2416, ← mul_assoc, mul_eq_one_comm.1 w, one_mul])
    obtain ⟨P, P', g, u, e2, pa⟩ := aux_sym_196 u₀ aux_sym_3759 a0 (e1.trans (e₀ ▸ aux_lem_17953 u₀ a e))
    choose π hπ using pa
    have aux_sym_6713 : ∀ i, g i ≠ 0 := fun i z => a0 _ ((hπ i).trans (by rw [z, zero_pow aux_sym_3759.ne']))
    have aux_sym_6746 := prod_eq_of_subgroup_complex_lem aux_sym_4826 aux_sym_6713 fun i => (spectrum.units_conjugate' (u := ⟨_, _, w, mul_eq_one_comm.1 w⟩)).le
      ((congrArg (spectrum ℂ) e2).ge ((aux_eq_lem_8622 u g).ge ⟨i, rfl⟩))
    have aux_sym_9569 : ∀ (g : aux_sym_3583 D.n ℂ) (ν : aux_sym_3583 D.n ℤ) (N : ℕ), (∏ i, g i ^ ν i) ^ N = ∏ i, (g i ^ N) ^ ν i := fun g ν N => by
      rw [← Finset.prod_pow]; simp only [← _root_.zpow_natCast, ← _root_.zpow_mul, mul_comm]
    have aux_sym_6762 : ∀ ν : aux_sym_3583 D.n ℤ, IsOfFinOrder (∏ i, a (π i) ^ ν i) ↔ ∏ i, g i ^ ν i = 1 := fun ν =>
      have e : (∏ i, a (π i) ^ ν i) ^ e = (∏ i, g i ^ ν i) ^ N := by simp only [aux_sym_9569, hπ]
      ⟨fun h => aux_sym_6746 ν (.of_pow (e ▸ h.pow) aux_sym_3759.ne'), fun h => isOfFinOrder_iff_pow_eq_one.2 ⟨_, e0, by rw [e, h, one_pow]⟩⟩
    obtain ⟨J, aux_sym_7167, aux_sym_4350⟩ := aux_sym_110 aux_sym_5381 u (e2 ▸ mul_mem (mul_mem aux_sym_9490 m) aux_sym_3055) aux_sym_8244 (N := N) fun s s' h => (prod_iff_of_complex_lem_2 aux_sym_6713 s s').1 (aux_sym_6746 _
      (isOfFinOrder_iff_pow_eq_one.2 ⟨_, aux_sym_3759, (aux_sym_9569 _ _ _).trans ((prod_iff_of_complex_lem_2 (fun i => pow_ne_zero N (aux_sym_6713 i)) s s').2 (by
        simpa only [← Finset.prod_pow, pow_right_comm _ N] using h))⟩))
    rw [hQ, ← eq_of_complex_lem_371 aux_sym_5381 aux_sym_3055 aux_sym_9490 w m, e2, ← funext aux_sym_7167, map_prod]
    have mem := (ty D.n c).mem_toFinset.2 ⟨q, minpoly ℚ δ, fun i => a (π i), v.hp.1, (natDegree_le_of_dvd (minpoly_dvd_charpoly δ)
      δ.charpoly_monic.ne_zero).trans_eq (δ.charpoly_natDegree_eq_dim.trans (Fintype.card_fin _)), d3,
        fun i => mem_rootSet'.2 ((mem_roots'.1 (aux_sym_5026 _)).imp_right (eval_map_algebraMap _ _).symm.trans), rfl⟩
    refine Finset.prod_eq_zero (Finset.mk_mem_product mem (Finset.mem_univ J)) ?_
    rcases aux_sym_4354 ({ν | IsOfFinOrder (∏ i, a (π i) ^ ν i)}, J) with h | ⟨x, x1, aux_sym_9368⟩
    · rw [← aeval_eq_lem_122]
      refine RingHom.mem_ker.1 (Ideal.span_le.2 ?_ h)
      rintro _ ⟨s, s', h, rfl⟩
      simpa [sub_eq_zero] using (prod_iff_of_complex_lem_2 aux_sym_6713 s s').1 ((aux_sym_6762 _).1 h)
    obtain ⟨h, c1, c2⟩ := aux_sym_4350 x (fun s s' h => by
      simpa [sub_eq_zero] using x1 _ (Ideal.subset_span ⟨s, s', (aux_sym_6762 _).2 ((prod_iff_of_complex_lem_2 aux_sym_6713 s s').2 h), rfl⟩)) aux_sym_9368
    refine (aux_sym_6568 ⟨_, c1.trans (aux_sym_3314 h (aux_sym_4780 c1 aux_sym_8244).1), fun Q q z z0 => ?_⟩).elim
    rw [← mul_one (aux_decl_54 _ z), ← aux_sym_5719, ← mul_assoc, eq_of_matrix_complex_lem_150 (v3 h).symm]
    refine c2 V V' Q (fun i => ?_) z z0
    rw [← e2, e1, ← eq_of_matrix_complex_lem_37 v2.symm, mul_assoc, aux_sym_5719, mul_one, ← pow_mul]
    exact (congrArg _ (map_pow (aux_sym_9735 aux_sym_6436) _ _).symm).trans (q _ _ ((AuxNs5964.aux_decl_371 k).pow_mem fx _)
      (((a3 _ ((AuxNs5964.aux_decl_371 k).pow_mem fx _)).1 _).2 ((a3 _ fx).2.2.1 _).symm))
  have B := (tan _ p j {a | ∃ σ, aux_sym_34 (k ⊔ k₁ ⊔ E) σ ∧ aux_sym_7954 (S.C D) σ y y a} Q fun a ⟨σ, f, m⟩ => (tan _ p j
    {a | aux_sym_4538 Q (auxDef_268 j a) = 0} Q fun _ => id).1 a fun i =>
      let ⟨q, v, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := a2 _ _ i σ inferInstance le (mul_pos (mul_pos aux_sym_6612 h_step_38290.1.pos) fl.1.pos) f
      ⟨_, A q v aux_sym_8407 aux_sym_6691, ((a1 σ fun z h => f z (le h)).1 a).1 m ▸ aux_sym_5404⟩).2 _
    (fun Q' h => h2 _ Q' inferInstance fun σ a f m => h a ⟨σ, f, m⟩) 1
  rw [hQ, one_smul, show aux_sym_5955 R _ = aux_sym_5955 R (exp (ad D.L ℂ μ)) from funext (Sum.forall.2 ⟨fun i => ?_, fun i => ?_⟩), map_prod] at B
  · exact Finset.prod_ne_zero_iff.2 (fun τ _ => aux_sym_5369 τ) B
  · simpa only [aux_sym_5955, Sum.elim_inl, Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul, aux_eq_lem_15803] using cls D _ (aux_sym_5248 D.L ℂ) θ μ aux_eq_lem_5927 h1 i
  simpa only [aux_sym_5955, Sum.elim_inr, Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul, aux_sym_5381.ex] using cls D _ aux_sym_2682 θ μ aux_sym_5381.lie h1 i

end aux_sym_6671.aux_sym_10769.K
