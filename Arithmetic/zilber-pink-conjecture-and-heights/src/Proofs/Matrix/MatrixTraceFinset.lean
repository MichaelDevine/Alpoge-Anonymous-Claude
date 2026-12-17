import Proofs.Measure.MeasurePolyMatrix18
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs644
open Matrix Finset

section
variable {F n : Type} [CommRing F] [Fintype n] [DecidableEq n] {d : ℕ} {G c u : Matrix n n F}
def aux_sym_6746 (c : Matrix (Fin d) (Fin d) F) : Matrix (Fin d) (Fin d) F := of fun k l => ((-c) ^ k.1 * c ^ l.1).trace
def AuxStruct4 (c : Matrix n n F) (k : ℕ) : Matrix n n F := if Odd k then c ^ k else 0
theorem aux_lem_24485 (a : aux_sym_3866 G c (-c)) (k : ℕ) : aux_sym_3866 G (AuxStruct4 c k) (-AuxStruct4 c k) := by
  unfold AuxStruct4
  split_ifs with h
  exacts [h.neg_pow c ▸ a.pow k, by simp [aux_sym_3866]]
theorem aux_lem_15657 (e : Commute u c) (k : ℕ) : Commute u (AuxStruct4 c k) := by
  unfold AuxStruct4
  split_ifs
  exacts [e.pow_right k, Commute.zero_right u]
end
variable {d : ℕ} [NeZero d] {G c u D M M' : Matrix (Fin d) (Fin d) ℝ} {T : ℝ}
def aux_sym_1921 (c : Matrix (Fin d) (Fin d) ℝ) : Prop := ∀ k : Fin d, c ^ k.1 *ᵥ Pi.single 0 1 = Pi.single k 1
def ev (c : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := ∑ k, x k • c ^ k.1
omit [NeZero d] in
theorem aux_lem_33529 (e : Commute D c) (x : Fin d → ℝ) : Commute D (ev c x) := Commute.sum_right _ _ _ fun k _ => (e.pow_right _).smul_right _
omit [NeZero d] in
theorem aux_lem_21905 (a : aux_sym_3866 G c (-c)) (x : Fin d → ℝ) : aux_sym_3866 G (ev c x) (ev (-c) x) := aux_sym_3866.aux_sym_39 fun k => (a.pow k).smul _
omit [NeZero d] in
theorem trace_eq_lem_8 (x y : Fin d → ℝ) : x ⬝ᵥ aux_sym_6746 c *ᵥ y = (ev (-c) x * ev c y).trace := by
  rw [ev, ev, Finset.sum_mul_sum]
  simp only [trace_sum, smul_mul_smul_comm, trace_smul, dotProduct, mulVec, aux_sym_6746, of_apply, Finset.mul_sum, smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
variable (y : aux_sym_1921 c)
include y
theorem aux_sym_1921.aux_sym_8264 (x : Fin d → ℝ) : ev c x *ᵥ Pi.single 0 1 = x := by
  rw [ev, sum_mulVec, sum_congr rfl fun k _ => by rw [smul_mulVec, y k]]
  exact (pi_eq_sum_univ' x).symm
theorem aux_sym_1921.aux_sym_4138 (e : Commute D c) : D = ev c (D *ᵥ Pi.single 0 1) := Matrix.ext fun i l => by
  have k : ∀ D, Commute D c → D i l = (c ^ l.1 *ᵥ D *ᵥ Pi.single 0 1) i := fun D e => by
    rw [mulVec_mulVec, ← (e.pow_right _).eq, ← mulVec_mulVec, y l]; simp
  rw [k D e, k _ (aux_lem_33529 (Commute.refl c) _).symm, y.aux_sym_8264]
variable (h : aux_sym_6279 G) (a : aux_sym_3866 G c (-c))
include h a
theorem aux_sym_1921.aux_sym_6746 : aux_sym_6279 (aux_sym_6746 c) ∧ aux_sym_3866 (aux_sym_6746 c) c (-c) := by
  have e : ∀ x, ev c (c *ᵥ x) = c * ev c x := fun x => by
    rw [y.aux_sym_4138 ((Commute.refl c).mul_left (aux_lem_33529 (Commute.refl c) x).symm), ← mulVec_mulVec, y.aux_sym_8264]
  refine ⟨⟨Matrix.ext fun k l => h.aux_lem_20041 (((a.symm h.1).pow k).mul (a.pow l)), fun x z => not_le.1 fun k => z ?_⟩, Matrix.ext fun i j => ?_⟩
  · rw [← y.aux_sym_8264 x, h.aux_decl_106 (aux_lem_21905 a x) ((trace_eq_lem_8 x x).symm.trans_le k), zero_mulVec]
  · rw [aux_sym_6188 (_ * _), aux_sym_6188 (_ * -c), ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, neg_mulVec, mulVec_neg,
      dotProduct_neg, trace_eq_lem_8, trace_eq_lem_8, e, h.aux_eq_lem_15434 (aux_lem_21905 a _) ((e _).symm ▸ a.mul (aux_lem_21905 a _)), mul_neg, neg_mul, trace_neg, mul_assoc]
theorem aux_sym_1921.aux_sym_310 (e : Commute D c) (t : ∀ k : ℕ, (c ^ k * D).trace = 0) : D = 0 :=
  h.aux_decl_106 (M' := ev (-c) (D *ᵥ Pi.single 0 1)) (by have := aux_lem_21905 a (D *ᵥ Pi.single 0 1); rwa [← y.aux_sym_4138 e] at this) (by
    rw [ev, Finset.sum_mul, trace_sum, sum_eq_zero fun k _ => by
      rw [← neg_one_smul ℝ c, smul_pow, smul_mul_assoc, smul_mul_assoc, trace_smul, trace_smul, t, smul_zero, smul_zero]])
theorem aux_sym_1921.aux_decl_120 (e : Commute u c) (s : u * u = -1) : aux_sym_3866 G u (-u) ∧ ∃ x : Fin d → ℝ, u = ∑ k, x k • AuxStruct4 c k := by
  obtain ⟨x, rfl⟩ : ∃ x, u = ev c x := ⟨_, y.aux_sym_4138 e⟩
  have o := h.aux_decl_120 (aux_lem_21905 a x) (aux_lem_33529 e.neg_right x).symm s
  refine ⟨o ▸ aux_lem_21905 a x, x, smul_right_injective _ (two_ne_zero' ℝ) ?_⟩
  show (2 : ℝ) • _ = (2 : ℝ) • _
  rw [two_smul, ← sub_neg_eq_add, ← o, ev, ev, ← sum_sub_distrib, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold AuxStruct4
  split_ifs with i
  · rw [i.neg_pow]; module
  · rw [(Nat.not_odd_iff_even.1 i).neg_pow]; simp
variable (T1 : 1 ≤ T) (t : -(c * c).trace ≤ T)
include T1 t
omit [NeZero d] y in
theorem aux_lem_389 (k : Fin d) : AuxNs231 G (c ^ k.1) (T ^ d) :=
  (((h.aux_decl_381 a).2.mono h (by rwa [neg_mul, trace_neg])).pow (by linarith) k).mono h (pow_le_pow_right₀ T1 k.2.le)
omit [NeZero d] y in
theorem aux_lem_33304 (k : Fin d) : AuxNs231 G (AuxStruct4 c k) (T ^ d) := by
  unfold AuxStruct4
  split_ifs
  exacts [aux_lem_389 h a T1 t k, fun x => by simpa [q] using mul_nonneg (by positivity) (h.aux_sym_6 x)]
theorem aux_sym_1921.aux_sym_6188 {E s : ℝ} (o : AuxNs231 G M s) (s0 : 0 ≤ s) (l : G 0 0 ≤ E) (i j : Fin d) : |(G * M) i j| ≤ (1 + s) * (T ^ d * E) := by
  have : ∀ k, G k k ≤ T ^ d * E := fun k => by
    have := aux_lem_389 h a T1 t k (Pi.single 0 1)
    rw [y k, q, q, ← AuxNs644.aux_sym_6188, ← AuxNs644.aux_sym_6188] at this
    exact this.trans (by gcongr)
  nlinarith [h.aux_sym_6188 o i j, this i, this j]
theorem aux_sym_1921.aux_decl_503 (aux_sym_1183 : 2 ≤ T) (aux_sym_3391 : d ≤ T) (e : Commute u c) (s : u * u = -1) : ∃ z : Fin d → ℤ,
    aux_sym_6279 (-(AuxNs644.aux_sym_6746 c * (∑ k, (z k : ℝ) • AuxStruct4 c k) * u)) ∧ ∀ i j, |(AuxNs644.aux_sym_6746 c * ∑ k, (z k : ℝ) • AuxStruct4 c k) i j| ≤ (T ^ d) ^ 7 := by
  obtain ⟨h, a⟩ := y.aux_sym_6746 h a
  obtain ⟨o, x, hx⟩ := y.aux_decl_120 h a e s
  have l : T ≤ T ^ d := le_self_pow₀ T1 (NeZero.ne d)
  have b := aux_lem_33304 h a T1 t
  have g := fun {M s} o s0 => y.aux_sym_6188 (M := M) (s := s) h a T1 t o s0 ((by simp [AuxNs644.aux_sym_6746] : _ = (d : ℝ)).trans_le (aux_sym_3391.trans l))
  generalize T ^ d = E at l b g
  generalize AuxNs644.aux_sym_6746 c = G at *
  have E2 := aux_sym_1183.trans l
  have f : ∑ k, (⌊E ^ 3 * x k⌋ : ℝ) • AuxStruct4 c k = E ^ 3 • u - ∑ k, Int.fract (E ^ 3 * x k) • AuxStruct4 c k := by
    rw [hx, smul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by rw [smul_smul, ← sub_smul, Int.self_sub_fract]
  have aux_sym_10448 : ∀ (w : Fin d → ℝ) B, (∀ k, |w k| ≤ B) → |∑ k, Int.fract (E ^ 3 * x k) * w k| ≤ E * B := fun w B k =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B fun i _ => by
      rw [abs_mul, Int.abs_fract]; exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (k i)).trans (by
        simpa using mul_le_mul_of_nonneg_right (aux_sym_3391.trans l) ((abs_nonneg _).trans (k 0))))
  refine ⟨fun k => ⌊E ^ 3 * x k⌋, ⟨?_, fun v z => ?_⟩, fun i j => ?_⟩
  · have := (aux_sym_3866.aux_sym_39 fun k : Fin d => (aux_lem_24485 a k).smul (⌊E ^ 3 * x k⌋ : ℝ)).mul o
    rw [transpose_neg, mul_assoc, transpose_mul G, h.1, this, ← (Commute.sum_right _ _ _ fun (k : Fin d) _ => (aux_lem_15657 e k).smul_right _).eq]
    simp
  · have := aux_sym_10448 (fun k => v ⬝ᵥ (G * (AuxStruct4 c k * u)) *ᵥ v) ((1 + E) * q G v) fun k => by
      rw [← mulVec_mulVec]
      exact (h.aux_decl_43 _ _).trans (by linarith [(b k).mul (aux_sym_6279.aux_sym_369 o s) (by linarith) v])
    have p := h.2 v z
    simp only [f, q, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, s, neg_sub, sub_mulVec,
      sum_mulVec, smul_mulVec, dotProduct_sub, dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_neg, mul_one, neg_mulVec,
      dotProduct_neg, smul_neg] at this p ⊢
    nlinarith [(abs_le.1 this).1, mul_pos p (by nlinarith [mul_pos (by linarith : 0 < E) (by nlinarith : 0 < E * E - (1 + E))] :
      0 < E ^ 3 - E * (1 + E))]
  · have := aux_sym_10448 (fun k => (G * AuxStruct4 c k) i j) _ fun k => g (b k) (by linarith) i j
    have p := g (aux_sym_6279.aux_sym_369 o s) zero_le_one i j
    simp only [f, mul_sub, Finset.mul_sum, mul_smul_comm, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ E ^ 3)]
    calc _ ≤ E ^ 3 * ((1 + 1) * (E * E)) + E * ((E * E + E * E) * (E * E)) := by gcongr; exact this.trans (by gcongr <;> nlinarith)
      _ = 2 * 2 * E ^ 5 := by ring
      _ ≤ E * E * E ^ 5 := by gcongr
      _ = _ := by ring
end aux_sym_6671.aux_sym_6529.AuxNs644
