import Proofs.IntermediateField.IntermediateFieldMvpolyPoly158

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9823.aux_sym_10149
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_3000 aux_sym_6671.L
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_6058 aux_sym_3395 aux_decl_38 aux_sym_79 AuxNs104)

theorem of_complex_lem_96 {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {H k k' : 𝔸} (h : H * H * H = H) (e : k' * k = 1)
    (r : H * (k * H * k') - k * H * k' * H = H - k * H * k') : L.aux_sym_7328 H k ∧ L.aux_sym_7328 H k' := by
  obtain ⟨a, b⟩ := aux_sym_4638 h r
  obtain ⟨a', b'⟩ := aux_sym_4638 (aux_eq_lem_15690 e h) (aux_sym_2220 r)
  rw [aux_eq_lem_10122 e] at a a'
  rw [aux_eq_lem_11307 e] at b b'
  generalize hq : complexDef_267 H = q at *
  generalize hr : complexDef_523 H = s at *
  simp only [L.aux_sym_7328, hq, hr]
  exact ⟨⟨by linear_combination (norm := noncomm_ring) q * k * q * e - a * k,
    by linear_combination (norm := noncomm_ring) s * k * s * e - k * s * e - b' * k⟩,
    by linear_combination (norm := noncomm_ring) e * q * k' * q - e * q * k' - k' * a',
    by linear_combination (norm := noncomm_ring) e * s * k' * s - k' * b⟩
def aux_sym_7815 {n : ℕ} (L : MatrixSumStruct n) {A : Type} [CommRing A] (t : A) (q a : aux_sym_5046 n A) (ξ : aux_sym_3583 n A) : A :=
  (q * (1 + ad L A (-ξ) + t • ad L A (-ξ) ^ 2) * a * q + (1 - q) * a * (1 - q)).det
theorem aux_eq_lem_12347 {n : ℕ} (L : MatrixSumStruct n) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (t q a ξ) :
    f (aux_sym_7815 L t q a ξ) = aux_sym_7815 L (f t) (q.map f) (a.map f) (f ∘ ξ) := by
  have e : ∀ X : aux_sym_5046 n A, f.mapMatrix (t • X) = f t • f.mapMatrix X := fun X => Matrix.ext fun i j => map_mul f _ _
  simp only [aux_sym_7815, f.map_det, map_add, map_mul, map_sub, map_one, e, map_pow, aux_eq_lem_14178, map_neg]
  simp only [RingHom.mapMatrix_apply, aux_eq_lem_10227]
theorem of_subring_lem_20 {n : ℕ} {L : MatrixSumStruct n} {A : Type} [CommRing A] {S : Subring A} {t : A} {ξ} (h : t ∈ S) (x : aux_sym_5750 S ξ) :
    AuxNs133 S (1 + ad L A ξ + t • ad L A ξ ^ 2) := (AuxNs133.aux_sym_62.add (.ad x)).add (pow_two (ad L A ξ) ▸ ((AuxNs133.ad x).mul (.ad x)).smul h)

variable {D : AuxStruct54} {c : aux_sym_3583 D.n ℝ} {𝔱 : aux_sym_5898 D.n} {p d d' d'' : ℕ} {v : aux_sym_360 p} {g g' δ : aux_sym_5046 D.n ℚ} {ξ aux_sym_444 : aux_sym_3583 D.n ℂ}
variable (c) in
def aux_sym_6817 (g : aux_sym_5046 D.n ℚ) : aux_sym_3583 D.n ℂ := D.co c (aux_sym_79 g c)
theorem aux_sym_3044 (m : c ∈ D.X) : AuxNs307 D.L (aux_sym_135 c) := aux_lem_30361 (connectedComponentIn_subset _ _ m)
theorem aux_sym_8164 (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) : aux_decl_427 D.L (aux_sym_135 c) *ᵥ ξ = ξ := by
  conv_lhs => rw [← h, mulVec_mulVec, aux_eq_lem_16556, aux_eq_lem_1232 (aux_sym_3044 m), ← aux_eq_lem_16556, h]
theorem aux_sym_8728 (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) : ad D.L ℂ ξ ^ 3 = 0 := ((aux_lem_11768 D).2.2 c m).2.1 ξ h
theorem aux_eq_lem_2314 (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) : D.e2 ξ * D.e2 (-ξ) = 1 := by
  rw [AuxStruct54.e2, AuxStruct54.e2, aux_eq_lem_14178]; exact aux_eq_lem_1726 (aux_sym_8728 m h)
theorem aux_eq_lem_10759 (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) (h' : D.pm c *ᵥ aux_sym_444 = aux_sym_444) : D.e2 (ξ + aux_sym_444) = D.e2 ξ * D.e2 aux_sym_444 := by
  have k := congrArg (· *ᵥ aux_sym_444) (complex_eq_lem_507 (L := D.L) (aux_sym_135 c) ξ)
  simp only [sub_mulVec, ← mulVec_mulVec, aux_sym_8164 m h, aux_sym_8164 m h', eq_sub_iff_add_eq] at k
  have u := congrArg (· *ᵥ ad D.L ℂ ξ *ᵥ aux_sym_444) (aux_sym_3044 m)
  simp only [← mulVec_mulVec, ← k, mulVec_add] at u
  have z : ad D.L ℂ ξ *ᵥ aux_sym_444 = 0 := by linear_combination (norm := module) (6 : ℂ)⁻¹ • u
  have s := aux_eq_lem_5927 (L := D.L) ξ aux_sym_444
  rw [z, aux_eq_zero_lem_1359, eq_comm, sub_eq_zero] at s
  have a := aux_sym_8728 (ξ := ξ + aux_sym_444) m (by rw [mulVec_add, h, h'])
  have b := aux_sym_8728 (ξ := ξ - aux_sym_444) m (by rw [mulVec_sub, h, h'])
  have a1 := aux_sym_8728 m h
  have aux_sym_8407 := aux_sym_8728 m h'
  rw [aux_sym_5935] at a
  rw [aux_sym_6328] at b
  rw [AuxStruct54.e2, AuxStruct54.e2, AuxStruct54.e2, aux_sym_5935]
  generalize ad D.L ℂ ξ = A at *
  generalize ad D.L ℂ aux_sym_444 = B at *
  have t1 : (6 : ℤ) • (A * B * B) = 0 := by
    linear_combination (norm := noncomm_ring) a + b - 2 * a1 + 4 * s * B + 2 * B * s
  have t2 : (6 : ℤ) • (A * A * B) = 0 := by
    linear_combination (norm := noncomm_ring) a - b - 2 * aux_sym_8407 + 4 * A * s + 2 * s * A
  exact aux_eq_lem_7702 s (by linear_combination (norm := module) (6 : ℂ)⁻¹ • t1) (by linear_combination (norm := module) (6 : ℂ)⁻¹ • t2)
theorem aux_sym_3431 (ch : N.aux_sym_8136) (m : c ∈ D.X) (h : aux_sym_10430 D D d g) : D.pm c *ᵥ aux_sym_6817 c g = aux_sym_6817 c g ∧
    (L.aux_sym_7328 (aux_decl_427 D.L (aux_sym_135 c)) (aux_decl_38 g⁻¹ * D.e2 (aux_sym_6817 c g)) ∧ L.aux_sym_7328 (aux_decl_427 D.L (aux_sym_135 c)) (D.e2 (-aux_sym_6817 c g) * aux_decl_38 g)) ∧
    (D.pm c * aux_decl_38 g⁻¹) *ᵥ aux_sym_6817 c g = (D.pm c * aux_decl_38 g⁻¹) *ᵥ (Complex.I • aux_sym_135 c) ∧ aux_sym_7815 D.L 2⁻¹ (D.pm c) (aux_decl_38 g⁻¹) 0 ≠ 0 := by
  obtain ⟨a, ⟨-, b⟩, e, -⟩ := ((ch D).1 c m).2 (aux_sym_79 g c) (h.2.1.2 c m)
  change D.pm c *ᵥ aux_sym_6817 c g = aux_sym_6817 c g at a
  rw [aux_eq_lem_15987, aux_eq_lem_2452] at b
  rw [aux_eq_lem_16556 D (aux_sym_79 g c), aux_eq_lem_2452, (aux_lem_11211 h).aux_decl_427 (aux_eq_lem_4216 h), aux_eq_lem_10122 (aux_eq_lem_10626 h), ← aux_eq_lem_16556] at e
  have u := (aux_lem_11211 (aux_lem_33225 h)).up (aux_eq_lem_10626 h) b
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, aux_eq_lem_10626 h, one_mulVec] at u
  have i : aux_decl_38 g⁻¹ * D.e2 (aux_sym_6817 c g) * (D.e2 (-aux_sym_6817 c g) * aux_decl_38 g) = 1 := by
    rw [mul_assoc, ← mul_assoc (D.e2 _), aux_eq_lem_2314 m a, one_mul, aux_eq_lem_10626 h]
  have r := u.rel (aux_sym_3044 m)
  rw [show aux_decl_427 D.L ((aux_decl_38 g⁻¹ * D.e2 (D.co c (aux_sym_79 g c))) *ᵥ aux_sym_135 c) = _ from ((aux_lem_11211 (aux_lem_33225 h)).mul (complex_lem_91 (aux_sym_8728 m a))).aux_decl_427 i _] at r
  have k := of_complex_lem_96 (aux_sym_3044 m) (mul_eq_one_comm.1 i) r
  refine ⟨a, k, ?_, fun z => e ?_⟩
  · have s := congrArg (· *ᵥ aux_sym_135 c) k.1.1
    have w := aux_sym_8164 m a
    rw [aux_decl_427, smul_mulVec, aux_eq_lem_10312] at w
    have w' : ad D.L ℂ (aux_sym_6817 c g) *ᵥ aux_sym_135 c = Complex.I • aux_sym_6817 c g := by
      conv_rhs => rw [← w, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    have z : D.pm c *ᵥ aux_sym_135 c = 0 := by simp [aux_eq_lem_16556, complexDef_267, aux_decl_427, smul_mulVec, add_mulVec, ← mulVec_mulVec, aux_sym_6513]
    simp only [← mulVec_mulVec, sub_mulVec, z, sub_zero, one_mulVec, AuxStruct54.e2, add_mulVec, smul_mulVec, pow_two, w', mulVec_smul,
      aux_sym_6513, smul_zero, add_zero, zero_mulVec, mulVec_add, ← aux_eq_lem_16556] at s ⊢
    rw [eq_neg_of_add_eq_zero_left s, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  · have := congrArg ((aux_decl_38 g).det * ·) z
    simp only [aux_sym_7815, neg_zero, aux_eq_zero_lem_1359, ← det_mul, mul_zero] at this
    rw [← this]
    refine congrArg _ ?_
    simp only [pow_two, mul_zero, smul_zero, add_zero, mul_one]
    linear_combination (norm := noncomm_ring) -(aux_eq_lem_4216 h * (1 - D.pm c))
theorem solve (hp : p.Prime) {T Y q : aux_sym_5046 D.n ℂ} (t : AuxNs133 (aux_sym_3135 v) T) (y : AuxNs133 (aux_sym_3135 v) Y) (r : AuxNs133 (aux_sym_3135 v) q) (h : aux_sym_5750 (aux_sym_3135 v) aux_sym_444)
    (a : q *ᵥ ξ = ξ) (e : T *ᵥ ξ = T *ᵥ aux_sym_444) (n : ¬ v.V.valuation (T * q + Y * (1 - q)).det < 1) : aux_sym_5750 (aux_sym_3135 v) ξ := by
  have i := (t.mul r).add (y.mul (AuxNs133.aux_sym_62.aux_sym_60 r))
  have u := (aux_sym_4613 (aux_le_lem_4959 i.det)).eq_of_not_lt n
  refine i.aux_sym_3958 (mem_of_prime_lem_55 hp i.det u) (inv_mul_cancel₀ fun z => by simp [z] at u) ?_
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, a, one_mulVec, sub_self, mulVec_zero, add_zero, e]
  exact t.aux_sym_317 h
theorem aux_sym_90 (ch : N.aux_sym_8136) (m : c ∈ D.X) (hp : p.Prime) (h : aux_sym_10430 D D d g) (h' : aux_sym_10430 D D d' g') (r : AuxNs133 (aux_sym_3135 v) (D.pm c))
    (i : aux_sym_5750 (aux_sym_3135 v) (Complex.I • aux_sym_135 c)) (t : 2⁻¹ ∈ aux_sym_3135 v) (a : AuxNs133 (aux_sym_3135 v) (aux_decl_38 g')) (x : aux_sym_5750 (aux_sym_3135 v) (aux_sym_6817 c (g' * g)))
    (n : ¬ v.V.valuation (aux_sym_7815 D.L 2⁻¹ (D.pm c) (aux_decl_38 g') (aux_sym_6817 c (g' * g))) < 1) : aux_sym_5750 (aux_sym_3135 v) (aux_sym_6817 c g) := by
  obtain ⟨b, -, e, -⟩ := aux_sym_3431 ch m h
  have k := (aux_sym_3431 ch m (aux_lem_5129 h' h)).2.1.2.1
  refine solve hp ((r.mul (of_subring_lem_20 t fun i => neg_mem (x i))).mul a) ((AuxNs133.aux_sym_62.aux_sym_60 r).mul a) r i b ?_ n
  rw [← aux_eq_lem_16556, aux_eq_lem_12289] at k
  have : D.pm c * D.e2 (-aux_sym_6817 c (g' * g)) * aux_decl_38 g' = D.pm c * D.e2 (-aux_sym_6817 c (g' * g)) * aux_decl_38 g' * aux_decl_38 g * (D.pm c * aux_decl_38 g⁻¹) := by
    linear_combination (norm := noncomm_ring) k * aux_decl_38 g⁻¹ - D.pm c * D.e2 (-aux_sym_6817 c (g' * g)) * aux_decl_38 g' * aux_eq_lem_4216 h
  change (D.pm c * D.e2 (-aux_sym_6817 c (g' * g)) * aux_decl_38 g') *ᵥ _ = (D.pm c * D.e2 (-aux_sym_6817 c (g' * g)) * aux_decl_38 g') *ᵥ _
  rw [this, ← mulVec_mulVec, e, mulVec_mulVec]
theorem aux_sym_1626 (ch : N.aux_sym_8136) (m : c ∈ D.X) {S : Subring ℂ} (h : aux_sym_10430 D D d g) (h' : aux_sym_10430 D D d' g') (u : aux_sym_10430 D D d'' δ) (t : 2⁻¹ ∈ S)
    (k : ∀ k, AuxNs133 S k → L.aux_sym_7328 (aux_decl_427 D.L (aux_sym_135 c)) k → AuxNs133 S (aux_decl_38 δ⁻¹ * k * aux_decl_38 δ)) (a : AuxNs133 S (aux_decl_38 g⁻¹)) (a' : AuxNs133 S (aux_decl_38 g'))
    (x : aux_sym_5750 S (aux_sym_6817 c g)) (x' : aux_sym_5750 S (aux_sym_6817 c g')) (z : aux_sym_5750 S (aux_decl_38 δ⁻¹ *ᵥ (-aux_sym_6817 c g + aux_sym_6817 c g'))) : AuxNs133 S (aux_decl_38 (δ⁻¹ * (g⁻¹ * g') * δ)) := by
  obtain ⟨b, ⟨e, -⟩, -⟩ := aux_sym_3431 ch m h
  obtain ⟨b', ⟨-, e'⟩, -⟩ := aux_sym_3431 ch m h'
  have := ((k _ (a.mul (of_subring_lem_20 t x)) e).mul (of_subring_lem_20 (L := D.L) t z)).mul (k _ ((of_subring_lem_20 t fun i => neg_mem (x' i)).mul a') e')
  have s : D.e2 (aux_decl_38 δ⁻¹ *ᵥ (-aux_sym_6817 c g + aux_sym_6817 c g')) = aux_decl_38 δ⁻¹ * (D.e2 (-aux_sym_6817 c g) * D.e2 (aux_sym_6817 c g')) * aux_decl_38 δ := by
    rw [← aux_eq_lem_10759 m (by rw [mulVec_neg, b]) b', AuxStruct54.e2, AuxStruct54.e2, (aux_lem_11211 (aux_lem_33225 u)).aux_eq_lem_13733 (aux_eq_lem_10626 u)]
    simp only [mul_add, add_mul, mul_one, aux_eq_lem_10626 u, pow_two, mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [← mul_assoc (aux_decl_38 δ), aux_eq_lem_4216 u, one_mul]
  change AuxNs133 S (aux_decl_38 δ⁻¹ * (aux_decl_38 g⁻¹ * D.e2 _) * aux_decl_38 δ * D.e2 _ * (aux_decl_38 δ⁻¹ * (D.e2 (-aux_sym_6817 c g') * aux_decl_38 g') * aux_decl_38 δ)) at this
  have l : ∀ {A B : aux_sym_5046 D.n ℂ}, A * B = 1 → ∀ X : aux_sym_5046 D.n ℂ, A * (B * X) = X := fun e X => by rw [← mul_assoc, e, one_mul]
  simpa only [s, aux_eq_lem_12289, mul_assoc, l (aux_eq_lem_4216 u), l (aux_eq_lem_2314 m b), l (aux_eq_lem_2314 m b')] using this

theorem split (aux_sym_1168 : aux_sym_10087) (b : aux_sym_6058 D c 𝔱) : ∃ (E E' : aux_sym_5046 D.n ℂ) (w : Fin D.n → ℤ), E' * E = 1 ∧ AuxNs133 aux_sym_4014.toSubalgebra.toSubring E ∧
    AuxNs133 aux_sym_4014.toSubalgebra.toSubring E' ∧ (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧ aux_decl_427 D.L (aux_sym_135 c) = E * diagonal (fun i => (w i : ℂ)) * E' ∧
    ∀ p (v : aux_sym_360 p) δ, aux_sym_6522 v c 𝔱 δ → ∃ l : _ → ℂ, aux_decl_38 δ = E * diagonal l * E' ∧ ∀ i, v.V.valuation (l i) = v.V.valuation p ^ w i := by
  obtain ⟨-, -, e, al, k⟩ := aux_sym_1168 D c 𝔱 b
  let E : aux_sym_5046 D.n ℂ := of fun i j => e j i
  have i : e.toMatrix (Pi.basisFun ℂ _) * E = 1 := e.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ _)
  have i' := mul_eq_one_comm.1 i
  have dg : ∀ (X : aux_sym_5046 D.n ℂ) (l : _ → ℂ), (∀ i, X *ᵥ e i = l i • e i) → X = E * diagonal l * e.toMatrix (Pi.basisFun ℂ _) := fun X l h => by
    rw [show E * diagonal l = X * E from Matrix.ext fun a j => (mul_diagonal ..).trans ((mul_comm _ _).trans (congrFun (h j) a).symm),
      mul_assoc, i', mul_one]
  have q : AuxNs133 aux_sym_4014.toSubalgebra.toSubring E := fun i j => mem_algebraicClosure_iff.2 (al j i)
  have wt : ∀ i, ∃ w : ℤ, (w = -1 ∨ w = 0 ∨ w = 1) ∧ aux_decl_427 D.L (aux_sym_135 c) *ᵥ e i = (w : ℂ) • e i := fun i => by
    obtain ⟨l, h⟩ := (k i).1 (Complex.I • aux_sym_135 c) (Submodule.smul_mem _ _ (aux_lem_3956.2 fun φ =>
      aux_lem_33201.1 b.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    rw [aux_sym_8511, ← aux_decl_427] at h
    have u := congrArg (· *ᵥ e i) (aux_sym_3044 b.1.1)
    simp only [← mulVec_mulVec, h, mulVec_smul, smul_smul] at u
    have : (l - -1) * (l * (l - 1)) = 0 := by linear_combination smul_left_injective ℂ (e.ne_zero i) u
    simp only [mul_eq_zero, sub_eq_zero] at this
    rcases this with rfl | rfl | rfl
    exacts [⟨-1, by simp, by simpa using h⟩, ⟨0, by simp, by simpa using h⟩, ⟨1, by simp, by simpa using h⟩]
  choose w aux_sym_3055 aux_sym_2416 using wt
  refine ⟨E, _, w, i, q, fun a j => q.aux_sym_3958 (x := fun a => e.toMatrix (Pi.basisFun ℂ _) a j) (aux_sym_4014.inv_mem q.det)
    (inv_mul_cancel₀ (det_ne_zero_of_left_inverse i)) (fun a => ?_) a, aux_sym_3055, dg _ _ aux_sym_2416, fun p v δ ⟨⟨_, h⟩, f, _, t⟩ => ?_⟩
  · exact (i' ▸ AuxNs133.aux_sym_62 : AuxNs133 _ (E * _)) a j
  choose l h' using fun i => (k i).2 _ (aux_lem_11211 h) fun x m => (Submodule.span_le (p := LinearMap.eqLocus (aux_decl_38 δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (aux_eq_lem_2452 δ _).symm.trans (congrArg aux_sym_135 ((eq_of_matrix_lem_481 δ a).trans (congrArg aux_sym_8218 (f a m))))) m
  exact ⟨l, dg _ _ h', fun i => t _ _ _ (e.ne_zero i) (by rw [aux_sym_8511]; exact aux_sym_2416 i) (h' i)⟩
section
variable {E E' : aux_sym_5046 D.n ℂ} {w : Fin D.n → ℤ} (i : E' * E = 1) (aux_sym_3055 : ∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1)
  (e : aux_decl_427 D.L (aux_sym_135 c) = E * diagonal (fun i => (w i : ℂ)) * E')
include i aux_sym_3055 e
theorem aux_sym_111 (m : c ∈ D.X) : ∃ (k : ℕ) (ε : Fin k → Fin D.n), k ≤ aux_sym_3558 D.L D.y₀ ∧ E.submatrix id ε * E'.submatrix ε id = D.pm c := by
  let ε := (Fintype.equivFin {i // w i = 1}).symm
  have q : E.submatrix id (ε ·) * E'.submatrix (ε ·) id = D.pm c := by
    rw [aux_eq_lem_16556, e, aux_eq_lem_10122 i, complexDef_267, diagonal_mul_diagonal, diagonal_add, ← diagonal_smul]
    ext a b
    simp only [mul_apply (N := E'), mul_apply (N := submatrix _ _ _), mul_diagonal, submatrix_apply, id]
    rw [ε.sum_comp fun s => E a s * E' s b, ← Finset.sum_subtype (Finset.univ.filter (w · = 1)) (by simp) fun s => E a s * E' s b,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases aux_sym_3055 s with r | r | r <;> norm_num [r]
  refine ⟨_, _, ?_, q⟩
  have n : ∀ y ∈ D.X, D.aux_sym_5787 ⊤ y := fun y a => ⟨a, fun _ _ _ _ => trivial, fun _ _ => aux_lem_29828⟩
  have r : (D.pm c).rank ≤ aux_sym_3558 D.L D.y₀ := by
    refine ((Submodule.finrank_mono (le_inf (fun _ _ => aux_lem_3956.2 fun _ => Submodule.mem_top) le_rfl)).trans_eq (finrank_complex_eq_lem_5 (n c m))).trans
      ((aux_le_lem_1167 (n _ (mem_connectedComponentIn D.mem)) m).trans (Nat.div_le_div_right (Submodule.finrank_mono inf_le_right)))
  have o : E'.submatrix (ε ·) id * E.submatrix id (ε ·) = 1 := by
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, i]
    exact submatrix_one _ (Subtype.val_injective.comp ε.injective)
  refine le_trans ?_ ((rank_mul_le_left _ (E.submatrix id (ε ·))).trans ((rank_mul_le_right (E'.submatrix (ε ·) id) _).trans r))
  rw [← q, ← Matrix.mul_assoc, o, Matrix.one_mul, o, rank_one, Fintype.card_fin]
omit e in
theorem conj {H : aux_sym_5046 D.n ℂ} (e : H = E * diagonal (fun i => (w i : ℂ)) * E') (hp : p.Prime) (a : AuxNs133 v.V.toSubring E) (a' : AuxNs133 v.V.toSubring E') (h : aux_sym_10430 D D d δ) {l : _ → ℂ}
    (f : aux_decl_38 δ = E * diagonal l * E') (u : ∀ i, v.V.valuation (l i) = v.V.valuation p ^ w i) :
    AuxNs133 v.V.toSubring ((p : ℂ) • aux_decl_38 δ) ∧ AuxNs133 v.V.toSubring ((p : ℂ) • aux_decl_38 δ⁻¹) ∧
      ∀ k, AuxNs133 v.V.toSubring k → L.aux_sym_7328 H k → AuxNs133 v.V.toSubring (aux_decl_38 δ⁻¹ * k * aux_decl_38 δ) := by
  have p0 : v.V.valuation p ≠ 0 := by simp [hp.ne_zero]
  have z : ∀ {x : ℂ} (k : ℤ), 0 ≤ k → v.V.valuation x = v.V.valuation p ^ k → x ∈ v.V := fun k o s =>
    aux_mem_lem_1664 (s.trans_le (zpow_le_one₀ (zero_lt_iff.2 p0) v.lt.le o))
  have f' : aux_decl_38 δ⁻¹ = E * diagonal (fun i => (l i)⁻¹) * E' := left_inv_eq_right_inv (aux_eq_lem_10626 h) (by
    rw [f, mul_assoc, mul_assoc E (diagonal fun i => (l i)⁻¹), ← mul_assoc E', i, one_mul, mul_assoc, ← mul_assoc (diagonal l), diagonal_mul_diagonal,
      show (fun i => l i * (l i)⁻¹) = fun _ => 1 from funext fun i => mul_inv_cancel₀ fun o => zpow_ne_zero _ p0 (by rw [← u, o, map_zero]),
      diagonal_one, one_mul, mul_eq_one_comm.1 i])
  have dg : ∀ l : Fin D.n → ℂ, (∀ i, p * l i ∈ v.V) → AuxNs133 v.V.toSubring ((p : ℂ) • (E * diagonal l * E')) := fun l s => by
    rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    refine (a.mul fun x y => ?_).mul a'
    rw [diagonal_apply]; split_ifs; exacts [s x, zero_mem _]
  refine ⟨f ▸ dg _ fun x => z (1 + w x) (by have := aux_sym_3055 x; omega) (by rw [map_mul, u, zpow_one_add₀ p0]),
    f' ▸ dg _ fun x => z (1 + -w x) (by have := aux_sym_3055 x; omega) (by rw [map_mul, map_inv₀, u, zpow_one_add₀ p0, _root_.zpow_neg]), fun k s t => ?_⟩
  rw [e, aux_iff_lem_593 i (mul_eq_one_comm.1 i), L.aux_sym_7328, complexDef_267, complexDef_523, diagonal_mul_diagonal, diagonal_add, diagonal_sub, ← diagonal_smul,
    ← diagonal_smul, ← diagonal_one, diagonal_sub, diagonal_sub] at t
  rw [show aux_decl_38 δ⁻¹ * k * aux_decl_38 δ = E * (diagonal (fun i => (l i)⁻¹) * (E' * k * E) * diagonal l) * E' by simp only [f, f', mul_assoc]]
  refine (a.mul fun x y => ?_).mul a'
  rw [mul_diagonal, diagonal_mul, mul_right_comm]
  by_cases o : w x ≤ w y
  · exact mul_mem (z (-w x + w y) (by omega) (by rw [map_mul, map_inv₀, u, u, zpow_add₀ p0, _root_.zpow_neg])) ((a'.mul s).mul a x y)
  have t1 := congrFun₂ t.1 x y
  have t2 := congrFun₂ t.2 x y
  rw [mul_diagonal, diagonal_mul] at t1 t2
  rw [show (E' * k * E) x y = 0 by
    rcases aux_sym_3055 x with r | r | r <;> rcases aux_sym_3055 y with r' | r' | r' <;> first | omega | simpa [r, r'] using t1 | simpa [r, r'] using t2, mul_zero]
  exact zero_mem _
end

theorem mem_of_subring_lem_21 {n : ℕ} {L : MatrixSumStruct n} {A : Type} [CommRing A] {S : Subring A} {t : A} {q a ξ} (h : t ∈ S) (r : AuxNs133 S q) (b : AuxNs133 S a)
    (x : aux_sym_5750 S ξ) : aux_sym_7815 L t q a ξ ∈ S :=
  ((((r.mul (of_subring_lem_20 h fun i => neg_mem (x i))).mul b).mul r).add (((AuxNs133.aux_sym_62.aux_sym_60 r).mul b).mul (AuxNs133.aux_sym_62.aux_sym_60 r))).det
theorem aux_decl_164 (ch : N.aux_sym_8136) (m : c ∈ D.X) (hp : p.Prime) {J : Type} [Fintype J] {a : J → aux_sym_5046 D.n ℚ} (ha : ∀ j, ∃ d, aux_sym_10430 D D d (a j))
    {t : J → ℚ} (h : aux_sym_10430 D D d g) (e : ∀ f : _ → _ × _, ∏ i : Fin D.n, g (f i).1 (f i).2 = ∑ j, t j * ∏ i, a j (f i).1 (f i).2)
    (l : ∀ j, (t j : ℂ) ∈ v.V) (r : AuxNs133 (aux_sym_3135 v) (D.pm c)) (i : aux_sym_5750 (aux_sym_3135 v) (Complex.I • aux_sym_135 c)) (aux_sym_5026 : ∀ j, AuxNs133 (aux_sym_3135 v) (aux_decl_38 (a j)))
    (aux_sym_5923 : AuxNs133 (aux_sym_3135 v) (aux_decl_38 g⁻¹)) : ∃ j, aux_sym_5750 (aux_sym_3135 v) (aux_sym_6817 c ((a j)⁻¹ * g)) := by_contra fun n => by
  obtain ⟨κ, k⟩ := det_complex_eq_lem_11 (D.pm c * aux_decl_38 g⁻¹) (D.pm c) ((1 - D.pm c) * aux_decl_38 g⁻¹) (1 - D.pm c)
  have s := v.V.valuation.map_sum_lt one_ne_zero (s := .univ) fun j _ => aux_sym_10448 (l j) (by_contra fun o => n ⟨j, by
    obtain ⟨_, hj⟩ := ha j
    obtain ⟨b, -, e, -⟩ := aux_sym_3431 ch m (aux_lem_5129 (aux_lem_33225 hj) h)
    rw [Matrix.mul_inv_rev, aux_eq_lem_11144 hj, aux_eq_lem_12289, ← mul_assoc] at e
    exact solve hp ((r.mul aux_sym_5923).mul (aux_sym_5026 j)) (((AuxNs133.aux_sym_62.aux_sym_60 r).mul aux_sym_5923).mul (aux_sym_5026 j)) r i b e o⟩ :
      v.V.valuation (D.pm c * aux_decl_38 g⁻¹ * aux_decl_38 (a j) * D.pm c + (1 - D.pm c) * aux_decl_38 g⁻¹ * aux_decl_38 (a j) * (1 - D.pm c)).det < 1)
  have o := k (aux_decl_38 g)
  rw [mul_assoc _ _ (aux_decl_38 g), mul_assoc _ _ (aux_decl_38 g), aux_eq_lem_10626 h, show D.pm c * 1 * D.pm c + (1 - D.pm c) * 1 * (1 - D.pm c) = 1 by
    linear_combination (norm := noncomm_ring) 2 * (aux_eq_lem_16336 m).1, det_one] at o
  refine s.ne (Eq.trans (congrArg _ (Eq.trans ?_ o.symm)) (map_one _))
  simp only [k, Finset.sum_mul, map_apply, ← Rat.cast_prod, e, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

open MvPolynomial IsLocalRing in
theorem aux_lem_5880 : auxDef_6772 := fun ch tor aux_sym_1168 t1 D c 𝔱 M b M0 aux_sym_7414 => by
  classical
  have m : c ∈ D.X := b.1.1
  obtain ⟨E, E', w, i, h_step_43461, h_step_4581, aux_sym_3055, e, hδ⟩ := split aux_sym_1168 b
  obtain ⟨k, ε, aux_sym_5284, f⟩ := aux_sym_111 i aux_sym_3055 e m
  obtain ⟨J, _, a, Λ, aux_sym_3836⟩ := AuxNs334 fun (y : {α // ∃ d, aux_sym_10430 D D d α}) (f : Fin D.n → Fin D.n × Fin D.n) => ∏ i, y.1 (f i).1 (f i).2
  have aux_sym_6682 : ∀ {S : Subring ℂ}, AuxNs133 S E → AuxNs133 S E' → AuxNs133 S (E.submatrix id ε) ∧ AuxNs133 S (E'.submatrix ε id) ∧ AuxNs133 S (D.pm c) := fun r r' =>
    ⟨fun _ _ => r _ _, fun _ _ => r' _ _, f ▸ AuxNs133.mul (fun _ _ => r _ _) fun _ _ => r' _ _⟩
  generalize E.submatrix id ε = Ξ at *
  generalize E'.submatrix ε id = G at *
  let Q : J → MvPolynomial (Fin k) ℂ := fun j => aux_sym_7815 D.L (C 2⁻¹) ((D.pm c).map C) ((aux_decl_38 (a j).1⁻¹).map C) (Ξ.map C *ᵥ X)
  have ev : ∀ j u, eval u (Q j) = aux_sym_7815 D.L 2⁻¹ (D.pm c) (aux_decl_38 (a j).1⁻¹) (Ξ *ᵥ u) := fun j u => by
    rw [aux_eq_lem_12347]
    congr 1 <;> [simp; (ext; simp); (ext; simp); (ext; simp [mulVec, dotProduct])]
  have aux_sym_1492 : (2 : ℂ)⁻¹ ∈ aux_sym_4014 := aux_sym_4014.inv_mem (natCast_mem _ 2)
  have aux_sym_8633 : AuxNs133 aux_sym_4014.toSubalgebra.toSubring (aux_sym_9261 D.L ℂ) := fun _ _ => intCast_mem _ _
  have aux_sym_7115 : aux_sym_5750 aux_sym_4014.toSubalgebra.toSubring (Complex.I • aux_sym_135 c) := aux_sym_8633.aux_sym_3958 (aux_sym_4014.inv_mem aux_sym_8633.det) (inv_mul_cancel₀ (det_ne_zero_lem_7 D.mem)) fun x => by
    rw [← single_one_dotProduct x (_ *ᵥ _), trace_eq_lem_82, aux_sym_8511, ← aux_decl_427, e]
    refine sum_mem fun y _ => (AuxNs133.ad fun z => ?_).mul ((h_step_43461.mul fun s t => ?_).mul h_step_4581) y y
    · rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    · rw [diagonal_apply]; split_ifs; exacts [intCast_mem _ _, zero_mem _]
  refine of_prime_lem_42 (aux_lem_18178 (aux_lem_18178 (tor D c 𝔱 M b M0) (aux_lt_lem_747 (M + Fintype.card J * Finset.univ.sup fun j => (Q j).totalDegree)))
    (aux_lem_18178 (aux_lem_18178 (aux_lem_18178 (of_matrix_complex_lem_125 h_step_43461) (of_matrix_complex_lem_125 h_step_4581)) (aux_lem_18178 (aux_lem_25320 fun x => aux_mem_lem_2650 (mem_algebraicClosure_iff.1 (aux_sym_7115 x)))
      (aux_lem_18178 (aux_mem_lem_2650 (mem_algebraicClosure_iff.1 aux_sym_1492)) (of_matrix_complex_lem_125 (of_matrix_lem_245 Λ))))) (aux_lem_25320 fun j => aux_lem_18178 (aux_lem_18178 (of_matrix_complex_lem_125 (of_matrix_lem_245 (a j).1))
        (of_matrix_complex_lem_125 (of_matrix_lem_245 (a j).1⁻¹))) (aux_eq_lem_2561 (mem_algebraicClosure_iff.1 (mem_of_subring_lem_21 aux_sym_1492 (aux_sym_6682 h_step_43461 h_step_4581).2.2 (of_matrix_lem_245 _) fun _ => zero_mem _))
          (aux_sym_3431 ch m (a j).2.choose_spec).2.2.2)))) fun p v hp ⟨⟨T, aux_sym_7269⟩, ⟨⟨aux_sym_3392, h_step_17443⟩, aux_sym_2058, r2, h_step_6469⟩, aux_sym_5026⟩ δ ty => ?_
  obtain ⟨h_step_23743, h_step_20628, aux_sym_816⟩ := aux_sym_6682 aux_sym_3392 h_step_17443
  obtain ⟨l, fl, ul⟩ := hδ p v δ ty
  obtain ⟨j₀, hk⟩ := ty.1
  obtain ⟨c1, c2, aux_sym_4428⟩ := conj i aux_sym_3055 e hp (aux_sym_3392.le aux_le_lem_4959) (h_step_17443.le aux_le_lem_4959) hk fl ul
  have := Nat.le_of_dvd M0 aux_sym_7414
  refine ⟨⟨?_, ?_, 1, 1, 1, p.coprime_one_left, aux_lem_3587 one_pos, aux_lem_3587 one_pos, by simp⟩, ?_⟩
  · obtain ⟨-, h1, h2, h3, -⟩ := aux_iff_lem_2089.1 hk
    exact aux_iff_lem_2089.2 ⟨hp.pos, h1, h2, h3, aux_lem_2171 hp hk c1, aux_lem_2171 hp (aux_lem_33225 hk) c2⟩
  · obtain ⟨o, u⟩ := t1 D c 𝔱 b
    obtain ⟨δ', t⟩ := T _ o
    exact (u p v 3 _ _ δ δ' hp (by omega) o o ty ⟨t.1, t.2.1, aux_lem_7013 aux_sym_7414 t.2.2.1, t.2.2.2⟩).2 dvd_rfl rfl ▸ t.2.2.1
  have := Fact.mk hp
  have := aux_sym_6144 (v := v) hp
  have cm : ∀ {x}, x ∈ aux_sym_3135 v → C x ∈ (MvPolynomial.map (σ := Fin k) v.V.subtype).range := fun h => ⟨C ⟨_, aux_le_lem_4959 h⟩, map_C ..⟩
  choose Q' hQ using fun j => show Q j ∈ (MvPolynomial.map v.V.subtype).range from
    mem_of_subring_lem_21 (cm r2) (fun _ _ => cm (aux_sym_816 _ _)) (fun _ _ => cm ((aux_sym_5026 j).1.2 _ _)) (AuxNs133.aux_sym_317 (fun _ _ => cm (h_step_23743 _ _)) fun x => ⟨X x, map_X ..⟩)
  have aux_sym_10871 : ∀ j u, eval (residue v.V ∘ u) (MvPolynomial.map (residue v.V) (Q' j)) = 0 ↔
      v.V.valuation (aux_sym_7815 D.L 2⁻¹ (D.pm c) (aux_decl_38 (a j).1⁻¹) (Ξ *ᵥ (v.V.subtype ∘ u))) < 1 := fun j u => by
    rw [← map_eval, aux_lem_21176, ← ev, ← hQ, ← map_eval]; rfl
  have cd : (Finset.univ.image (ZMod.castHom (dvd_refl p) (ResidueField v.V))).card = p := by
    rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ, ZMod.card]
  obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := aux_decl_297 (Finset.univ.image (ZMod.castHom (dvd_refl p) _)) (fun j => MvPolynomial.map (residue v.V) (Q' j))
    (fun j o => by
      have := (aux_sym_10871 j 0).1 (by rw [o, map_zero])
      rw [show v.V.subtype ∘ (0 : Fin k → _) = 0 from rfl, mulVec_zero] at this
      exact this.ne (aux_sym_5026 j).2)
    (d := Finset.univ.sup fun j => (Q j).totalDegree) (fun j => le_trans (by
      rw [← hQ]
      exact Finset.sup_mono ((support_map_subset ..).trans_eq (support_map_of_injective _ Subtype.val_injective).symm))
      (Finset.le_sup (f := fun j => (Q j).totalDegree) (Finset.mem_univ j))) (by omega)
  let a' : Option J → aux_sym_5046 D.n ℚ := fun o => o.elim 1 fun j => (a j).1⁻¹
  have ha : ∀ o, (∃ d, aux_sym_10430 D D d (a' o)) ∧ AuxNs133 (aux_sym_3135 v) (aux_decl_38 (a' o)) ∧ AuxNs133 (aux_sym_3135 v) (aux_decl_38 (a' o)⁻¹) := by
    rintro (_ | j)
    · exact ⟨⟨1, aux_lem_3587 one_pos⟩, of_prime_coprime_lem_5 hp p.coprime_one_left (aux_lem_3587 one_pos), of_prime_coprime_lem_5 hp p.coprime_one_left (aux_lem_33225 (aux_lem_3587 one_pos))⟩
    · obtain ⟨_, h⟩ := (a j).2
      exact ⟨⟨_, aux_lem_33225 h⟩, (aux_sym_5026 j).1.2, (aux_eq_lem_11144 h).symm ▸ (aux_sym_5026 j).1.1⟩
  let u := fun {ξ} (x : aux_sym_5750 (aux_sym_3135 v) ξ) y => (⟨_, aux_le_lem_4959 (h_step_20628.aux_sym_317 x y)⟩ : v.V)
  let AuxStruct245 := fun β (z : Option J × _) => β ∈ aux_sym_6570.aux_decl_241 D p M δ ∧ ∃ d η η', Nat.Coprime d p ∧ aux_sym_10430 D D d η ∧ aux_sym_10430 D D d η' ∧ β * η = η' * δ ∧
    ∃ x : aux_sym_5750 (aux_sym_3135 v) (aux_sym_6817 c (a' z.1 * η')), residue v.V ∘ u x = z.2
  have A : ∀ β ∈ aux_sym_6570.aux_decl_241 D p M δ, ∃ z ∈ Z, AuxStruct245 β z := fun β hβ => by
    obtain ⟨d, η, η', o, h, h', s⟩ := hβ.2.2
    have aux_sym_2634 := fun {ξ} (x : aux_sym_5750 (aux_sym_3135 v) ξ) => aux_sym_619 (residue v.V ∘ u x) fun y => by
      obtain ⟨n, t, t', r⟩ := h_step_20628.aux_sym_317 x y
      refine Finset.mem_image.2 ⟨n, Finset.mem_univ _, Eq.symm ?_⟩
      rw [map_intCast, ← map_intCast (residue v.V), Function.comp, ← sub_eq_zero, ← map_sub, aux_lem_21176]
      exact Eq.trans_lt (congrArg _ (sub_eq_of_eq_add' r)) (aux_sym_10448 t' v.lt)
    by_cases x : aux_sym_5750 (aux_sym_3135 v) (aux_sym_6817 c (1 * η'))
    · exact ⟨_, (aux_sym_2634 x).1, hβ, d, η, η', o, h, h', s, x, rfl⟩
    obtain ⟨j, y⟩ := aux_decl_164 ch m hp (fun j => (a j).2) h' (fun f => (congrFun (aux_sym_3836 ⟨η', d, h'⟩) f).trans (Finset.sum_apply ..)) (fun j => aux_le_lem_4959 (by
      simp only [mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod]
      exact sum_mem fun f _ => mul_mem (h_step_6469 j f) (prod_mem fun _ _ => of_prime_coprime_lem_5 hp o h' _ _))) aux_sym_816 aux_sym_2058 (fun j => (aux_sym_5026 j).1.1) (of_prime_coprime_lem_5 hp o (aux_lem_33225 h'))
    obtain ⟨⟨_, r⟩, -⟩ := ha (some j)
    refine ⟨_, (aux_sym_2634 y).2 j ((aux_sym_10871 j _).2 (by_contra fun n => x ?_)), hβ, d, η, η', o, h, h', s, y, rfl⟩
    rw [show v.V.subtype ∘ u y = G *ᵥ _ from rfl, mulVec_mulVec, f, show D.pm c *ᵥ aux_sym_6817 c ((a j).1⁻¹ * η') = _ from (aux_sym_3431 ch m (aux_lem_5129 r h')).1] at n
    exact (one_mul η').symm ▸ aux_sym_90 ch m hp h' r aux_sym_816 aux_sym_2058 r2 (aux_sym_5026 j).1.2 y n
  have B : ∀ β β' z, AuxStruct245 β z → AuxStruct245 β' z → AuxNs133 v.V.toSubring (aux_decl_38 (β⁻¹ * β')) := by
    rintro β β' z ⟨hβ, d, η, θ, o, h, g, s, x, y⟩ ⟨-, d', η', θ', o', h', g', s', x', y'⟩
    obtain ⟨⟨_, r⟩, r1, h_step_2610⟩ := ha z.1
    choose t t1 t2 using fun n => eq_of_prime_lem_123 hp (sub_mem (h_step_20628.aux_sym_317 x' n) (h_step_20628.aux_sym_317 x n)) ((aux_lem_21176 (u x' n - u x n)).1 (by
      rw [map_sub, sub_eq_zero]; exact congrFun (y'.trans y.symm) n))
    have := aux_sym_1626 ch m (aux_lem_5129 r g) (aux_lem_5129 r g') hk (aux_le_lem_4959 r2) aux_sym_4428 (by
      rw [Matrix.mul_inv_rev, aux_eq_lem_12289]; exact ((of_prime_coprime_lem_5 hp o (aux_lem_33225 g)).mul h_step_2610).le aux_le_lem_4959) (aux_eq_lem_12289 .. ▸ (r1.mul (of_prime_coprime_lem_5 hp o' g')).le aux_le_lem_4959)
      (fun n => aux_le_lem_4959 (x n)) (fun n => aux_le_lem_4959 (x' n)) (by
        rw [neg_add_eq_sub, ← (aux_sym_3431 ch m (aux_lem_5129 r g)).1, ← (aux_sym_3431 ch m (aux_lem_5129 r g')).1, ← f, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub,
          show G *ᵥ _ - G *ᵥ _ = (p : ℂ) • t from funext t2, mulVec_smul, mulVec_smul, ← smul_mulVec]
        exact c2.aux_sym_317 ((h_step_23743.le aux_le_lem_4959).aux_sym_317 t1))
    have := (((of_prime_coprime_lem_5 hp o h).le aux_le_lem_4959).mul this).mul ((of_prime_coprime_lem_5 hp o' (aux_lem_33225 h')).le aux_le_lem_4959)
    rwa [← aux_eq_lem_12289, ← aux_eq_lem_12289, Matrix.mul_inv_rev, mul_assoc θ⁻¹, ← mul_assoc _ (a' _), aux_eq_lem_14076 r, one_mul, mul_assoc δ⁻¹, mul_assoc θ⁻¹, ← s',
      ← mul_assoc δ⁻¹, ← Matrix.mul_inv_rev, ← s, Matrix.mul_inv_rev, ← mul_assoc η, ← mul_assoc η, aux_eq_lem_8832 h, one_mul, mul_assoc, mul_assoc,
      aux_eq_lem_8832 h', mul_one] at this
  choose! t ht using fun z (h : ∃ β, AuxStruct245 β z) => h
  refine ⟨Z.image t, Finset.card_image_le.trans_lt (aux_sym_7014.trans_le ?_), fun β hβ => ?_⟩
  · rw [cd]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp.pos aux_sym_5284)
  obtain ⟨z, o, s⟩ := A β hβ
  have r := ht z ⟨β, s⟩
  exact ⟨_, Finset.mem_image_of_mem t o, r.1, aux_lem_24660 hp (Nat.coprime_of_lt_prime M0.ne' (by omega) hp).symm (j := 1) (j' := 1)
    ((pow_one p).symm ▸ r.1.1) ((pow_one p).symm ▸ hβ.1) (aux_lem_4045 r.1.2.1 (aux_lem_5075 hβ.2.1)) (B _ _ z r s) (B _ _ z s r)⟩

end aux_sym_6671.aux_sym_9823.aux_sym_10149
