import Proofs.Matrix.MatrixSubringSubmonoid
import Proofs.Matrix.MatrixLinearMapRingHom19
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.aux_sym_10
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R] {Λ : AuxStruct24 l} {A : Subring R} {Ψ h_step_17131 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : aux_sym_5046 n R}

variable {w w' : auxDef_3015 l}
variable (H Λ) in
def AuxNs6635 (w : auxDef_3015 l) : Prop := ∃ ω ∈ aux_sym_1475 H Λ, ∀ v, w v = ω v
theorem AuxNs6635.aux_sym_62 : AuxNs6635 H Λ (.refl _) := ⟨1, one_mem _, fun _ => rfl⟩
theorem AuxNs6635.mul (h : AuxNs6635 H Λ w) (h' : AuxNs6635 H Λ w') : AuxNs6635 H Λ (w'.trans w) :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, mul_mem a c, fun v => by rw [AddEquiv.trans_apply, b, d]; rfl⟩
theorem AuxNs6635.aux_decl_130 (h : AuxNs6635 H Λ w) : AuxNs6635 H Λ w.symm :=
  let ⟨_, a, b⟩ := h; let ⟨ω, c, d, _⟩ := aux_le_lem_7429 a
  ⟨ω, c, fun v => w.symm_apply_eq.2 (by rw [b]; exact (LinearMap.congr_fun d v).symm)⟩
variable (H Λ A) in
def aux_sym_3053 : Set (aux_sym_5046 n R) := {g | g ∈ G H Λ A ∧ ∃ w, aux_sym_87 H w g ∧ AuxNs6635 H Λ w}
theorem aux_sym_3053.mul (h : g ∈ aux_sym_3053 H Λ A) (h' : g' ∈ aux_sym_3053 H Λ A) : g * g' ∈ aux_sym_3053 H Λ A :=
  let ⟨a, _, b, b'⟩ := h; let ⟨c, _, d, d'⟩ := h'; ⟨mul_mem a c, _, b.mul d, b'.mul d'⟩
theorem aux_sym_3053.tor (h : g ∈ T H A) : g ∈ aux_sym_3053 H Λ A := ⟨aux_lem_7219 h, _, aux_lem_4425 h, .aux_sym_62⟩
theorem aux_sym_3053.aux_decl_130 (γ : AuxStruct77 H R) (h : g ∈ aux_sym_3053 H Λ A) : ∃ g' ∈ aux_sym_3053 H Λ A, g * g' = 1 :=
  let ⟨a, _, b, b'⟩ := h; let ⟨g', c, d⟩ := aux_lem_3476 γ a; ⟨g', ⟨c, _, b.aux_decl_130 d, b'.aux_decl_130⟩, d⟩
theorem aux_sym_3053.N [Nontrivial R] (γ : AuxStruct77 H R) (h : g ∈ aux_sym_3053 H Λ A) : g ∈ N H Λ A :=
  let ⟨a, _, b, _⟩ := h; ⟨a, fun j hj => let ⟨i, e, _⟩ := b.ex γ a j; ⟨i, b.aux_sym_139 hj e⟩⟩
theorem aux_sym_8482 (γ : AuxStruct77 H R) (hm : IsUnit (m : R)) : ∃ p : R, 2 * p = m ∧ IsUnit p :=
  ⟨Ring.inverse 2 * m, by rw [← mul_assoc, Ring.mul_inverse_cancel _ γ.two, one_mul], γ.two.ringInverse.mul hm⟩
theorem AuxNs1249.aux_eq_lem_8010 (γ : AuxNs1249 H R) (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) (e : H.wt i + H.wt j = 0) : ∃ p : R, IsUnit p ∧ ∀ a ∈ A, ∀ b ∈ A,
    p * b * a = -1 → ∃ s ∈ aux_sym_3053 H Λ A, x H i a = x H j (-b) * s * x H j (-b) := by
  have hj := aux_ne_zero_lem_1050 e hi
  obtain ⟨m, ν, c, hm⟩ := γ.aux_sym_3150 j i hj ((add_comm _ _).trans e)
  obtain ⟨p, hp, up⟩ := aux_sym_8482 γ.toAuxStruct77 hm
  refine ⟨p, up, fun a ha b hb f => ⟨_, ⟨mul_mem (mul_mem (aux_mem_lem_2281 hj (aux_mem_lem_1490 e h) hb) (aux_mem_lem_2281 hi h ha)) (aux_mem_lem_2281 hj (aux_mem_lem_1490 e h) hb), _,
    aux_lem_12128 γ.toAuxStruct77 c hp f, _, aux_sym_5287 c (aux_mem_lem_1490 e h), fun _ => rfl⟩, ?_⟩⟩
  rw [mul_assoc, mul_assoc, aux_eq_lem_8999 γ.toAuxStruct77 hj, mul_one, ← mul_assoc, mul_eq_one_comm.1 (aux_eq_lem_8999 γ.toAuxStruct77 hj b), one_mul]
theorem aux_sym_87.pass [Nontrivial R] (γ : AuxStruct77 H R) (hg : g ∈ G H Λ A) (h : aux_sym_87 H w g) (hi : H.wt i ≠ 0) (k : H.wt i ∈ Λ) :
    ∃ i' c, H.wt i' = w.symm (H.wt i) ∧ H.wt i' ≠ 0 ∧ H.wt i' ∈ Λ ∧ ∀ a, x H i a * g = g * x H i' (c * a) := by
  obtain ⟨g', g1, e⟩ := aux_lem_3476 γ hg
  obtain ⟨i', e1, e2⟩ := (h.aux_decl_130 e).ex γ g1 i
  refine ⟨i', g' i' i, e1, e1 ▸ (map_ne_zero_iff _ w.symm.injective).2 hi, by simpa using add_mem e2 k, fun a => ?_⟩
  rw [← one_mul (x H i a), ← e, mul_assoc g, (h.aux_decl_130 e).conj (aux_lem_5962 γ g1) hi e1, mul_assoc, mul_assoc, mul_eq_one_comm.1 e, mul_one]
theorem aux_eq_lem_11783 (γ : AuxStruct77 H R) (h : g ∈ aux_sym_10408 H Λ ⊤ ν) (v) : aux_sym_1158 H R v * g * aux_sym_1158 H R v = aux_sym_1158 H R v := Matrix.ext fun a b => by
  rw [aux_sym_1158, mul_diagonal, diagonal_mul, diagonal_apply]
  by_cases f : H.wt a = H.wt b
  · rw [sub_eq_zero.1 (show g a b - (1 : aux_sym_5046 n R) a b = 0 from ((aux_sym_4018 γ).1 h).2 a b fun z => aux_ne_zero_lem_181 z (sub_eq_zero.2 f)), one_apply, ← f]
    split_ifs <;> simp
  · rw [if_neg fun z : a = b => f (by rw [z])]
    split_ifs with p q
    exacts [(f (p.trans q.symm)).elim, mul_zero _, by simp, by simp]
theorem aux_eq_lem_9392 (v) : aux_sym_1158 H R v * aux_sym_1158 H R v = aux_sym_1158 H R v := by
  rw [aux_sym_1158, diagonal_mul_diagonal]; congr 1; funext a; split_ifs <;> simp
theorem aux_sym_1952 {P Q u u' : aux_sym_5046 n R} (h1 : g * Q = P * g * Q) (h2 : P * g' = g' * Q) (h3 : P * u * P = P) (h4 : Q * u' * Q = Q)
    (e : u * g = g' * u') : g * Q = g' * Q :=
  calc g * Q = P * u * P * g * Q := by rw [h3, ← h1]
    _ = P * u * (P * g * Q) := by simp only [mul_assoc]
    _ = P * (u * g) * Q := by rw [← h1]; simp only [mul_assoc]
    _ = g' * (Q * u' * Q) := by rw [e, ← mul_assoc, h2]; simp only [mul_assoc]
    _ = g' * Q := by rw [h4]
theorem AuxNs1249.aux_sym_35 (γ : AuxNs1249 H R) (h : aux_sym_10576 H.L g) (e : g * aux_sym_1158 H R 0 = aux_sym_1158 H R 0) : g ∈ AuxStruct242 H R {0} := fun a b f => by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (show H.wt a - H.wt b ≠ 0 from f)
  obtain ⟨z, hz⟩ := γ.toAuxStruct77.aux_decl_300 (aux_eq_lem_6703 (Pi.single k 1))
  have z0 : aux_sym_1158 H R 0 *ᵥ z = z := funext fun s => by
    rw [aux_sym_1158, mulVec_diagonal]
    split_ifs with p
    exacts [one_mul _, by rw [γ.toAuxStruct77.aux_decl_429 (S := {0}) (y := z) (hz ▸ aux_mem_lem_1427 _) p, mul_zero]]
  have aux_sym_7014 : g *ᵥ z = z := by rw [← z0, mulVec_mulVec, e]
  have := h z
  rw [aux_sym_7014, ← hz] at this
  have := aux_sym_6188 this a b
  rw [aux_sym_92, mul_diagonal, diagonal_mul, dotProduct_single, dotProduct_single, mul_one, mul_one] at this
  exact (γ.sep a b k hk).mul_right_eq_zero.1 (by push_cast; linear_combination -this)
theorem aux_sym_87.aux_sym_1814 (h : aux_sym_87 H w g) (v) : g * aux_sym_1158 H R v = aux_sym_1158 H R (w v) * g * aux_sym_1158 H R v := by rw [h.aux_decl_188, mul_assoc, aux_eq_lem_9392]
theorem AuxNs1249.aux_sym_1626 (γ : AuxNs1249 H R) (hm : aux_sym_10576 H.L g) (h0 : g * aux_sym_1158 H R 0 = aux_sym_1158 H R 0 * g * aux_sym_1158 H R 0) (hg : g' ∈ G H Λ A) (h : aux_sym_87 H w g')
    {u u'} (hu : u ∈ aux_sym_10408 H Λ ⊤ μ) (hu' : u' ∈ aux_sym_10408 H Λ ⊤ ν) (e : u * g = g' * u') : g = g' := by
  obtain ⟨s, s1, s2⟩ := aux_lem_3476 γ.toAuxStruct77 hg
  have h1 := aux_sym_1952 h0 (by simpa only [map_zero] using h.aux_decl_188 0) (aux_eq_lem_11783 γ.toAuxStruct77 hu 0) (aux_eq_lem_11783 γ.toAuxStruct77 hu' 0) e
  have h2 := h.mul (aux_lem_5583 (γ.aux_sym_35 ((aux_lem_5962 γ.toAuxStruct77 s1).mul hm) (by rw [mul_assoc, h1, ← mul_assoc, mul_eq_one_comm.1 s2, one_mul])))
  rw [← mul_assoc, s2, one_mul] at h2
  ext a b
  simpa [aux_sym_1158] using aux_sym_6188 (aux_sym_1952 (h2.aux_sym_1814 (H.wt b)) (h.aux_decl_188 _) (aux_eq_lem_11783 γ.toAuxStruct77 hu _) (aux_eq_lem_11783 γ.toAuxStruct77 hu' _) e) a b
theorem aux_eq_lem_1945 : aux_sym_6671.aux_sym_9261 H.L R * aux_sym_1158 H R 0 = aux_sym_1158 H R 0 * aux_sym_6671.aux_sym_9261 H.L R := Matrix.ext fun a b => by
  rw [aux_sym_1158, mul_diagonal, diagonal_mul]
  by_cases f : H.wt a + H.wt b = 0
  · simp [eq_neg_of_add_eq_zero_right f]
  · have : (H.L.c a * H.L.c b).trace = 0 := Finset.sum_eq_zero fun s _ => (Matrix.mul_apply (M := H.L.c a) (N := H.L.c b)).trans <|
      Finset.sum_eq_zero fun t _ => by_contra fun z => f (by
      have h1 := H.aux_sym_8744 _ _ _ (left_ne_zero_of_mul z)
      rw [H.aux_sym_8744 _ _ _ (right_ne_zero_of_mul z), ← add_assoc] at h1
      simpa using h1)
    simp [aux_sym_6671.aux_sym_9261, this]
theorem aux_eq_lem_5276 (hi : H.wt i = 0) : ad H.L R (Pi.single i 1) = diagonal fun a => (H.L.c i a a : R) := by
  rw [aux_sym_7816]; ext a b
  by_cases f : a = b
  · simp [f]
  · simp [f, show H.L.c i a b = 0 from by_contra fun z => f (aux_ne_zero_lem_1029 hi z).1]
theorem aux_eq_lem_9390 [IsDomain R] (γ : AuxStruct77 H R) (h : g ∈ N H Λ A) (e : g * g' = 1) : g' * aux_sym_1158 H R 0 = aux_sym_1158 H R 0 * g' * aux_sym_1158 H R 0 := by
  have hm := aux_lem_5962 γ h.1
  have h0 : ∀ a j, H.wt a = 0 → H.wt j ≠ 0 → g a j = 0 := fun a j f hj => by_contra fun z => by
    obtain ⟨i, hi⟩ := h.2 j hj
    obtain rfl : a = i := by_contra fun y => z (hi a y)
    have c1 := hm.aux_eq_lem_13733 e (Pi.single j 1)
    have c2 : ∀ M, g' * (g * M) = M := fun M => by rw [← mul_assoc, mul_eq_one_comm.1 e, one_mul]
    have aux_sym_10146 : (g * ad H.L R (Pi.single j 1) * g') ^ 3 = g * ad H.L R (Pi.single j 1) ^ 3 * g' := by simp only [pow_succ, pow_zero, one_mul, mul_assoc, c2]
    rw [← c1, γ.aux_sym_8728 j hj, mul_zero, zero_mul, aux_sym_139 hi, aux_sym_8511, aux_eq_lem_5276 f, smul_pow, diagonal_pow] at aux_sym_10146
    have aux_sym_10046 := γ.inj (y := Pi.single a 1) (by
      rw [aux_eq_lem_5276 f, ← diagonal_zero]; congr 1; funext s
      simpa [z] using aux_sym_6188 aux_sym_10146 s s)
    simpa using congrFun aux_sym_10046 a
  have h1 : gᵀ * aux_sym_1158 H R 0 = aux_sym_1158 H R 0 * gᵀ * aux_sym_1158 H R 0 := Matrix.ext fun a b => by
    rw [aux_sym_1158, mul_diagonal, mul_diagonal, diagonal_mul, transpose_apply]
    by_cases p : H.wt a = 0 <;> by_cases q : H.wt b = 0 <;> simp [p, q, h0]
  have h2 : aux_sym_6671.aux_sym_9261 H.L R * g' = gᵀ * aux_sym_6671.aux_sym_9261 H.L R := by
    conv_lhs => rw [← hm.aux_sym_9261 e]
    rw [mul_assoc, e, mul_one]
  refine ((isUnit_iff_isUnit_det _).2 γ.aux_sym_9261).mul_left_cancel ?_
  rw [← mul_assoc, h2, mul_assoc, aux_eq_lem_1945, ← mul_assoc, h1, ← mul_assoc, ← mul_assoc, aux_eq_lem_1945, mul_assoc _ _ g', h2]
  simp only [mul_assoc, aux_eq_lem_1945]

theorem AuxNs1249.aux_eq_lem_8754 [Nontrivial R] (γ : AuxNs1249 H R) (hμ : aux_sym_7723 H Λ μ) (hν : aux_sym_7723 H Λ ν) {J : Set (aux_sym_5046 n R)} (h1 : 1 ∈ J)
    (aux_sym_5952 : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ν ∨ ¬IsUnit a → ∀ y ∈ J, x H i a * y ∈ J) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ aux_sym_10408 H Λ ⊤ μ, ∃ s ∈ aux_sym_3053 H Λ ⊤, ∃ y ∈ J, g = u * s * y := by
  have := AuxNs334 γ.toAuxStruct77 γ.aux_sym_8325 (Z := {z | ∃ s ∈ aux_sym_3053 H Λ ⊤, ∃ y ∈ J, z = s * y}) ?_ hμ ⟨1, aux_sym_3053.tor (one_mem _), 1, h1, (one_mul _).symm⟩
    (by rintro t _ ⟨s, a, u, b, rfl⟩; exact ⟨_, aux_sym_3053.mul (aux_sym_3053.tor (aux_sym_10577 t)) a, u, b, (mul_assoc _ _ _).symm⟩) hg
  · obtain ⟨u, a, _, ⟨s, b, u', c, rfl⟩, e⟩ := this
    exact ⟨u, a, s, b, u', c, e.trans (mul_assoc _ _ _).symm⟩
  rintro i j hi aux_sym_5336 e a _ ⟨s, ⟨s1, w, s2⟩, u, hu, rfl⟩
  obtain ⟨i', c, e1, p1, p2, aux_sym_838⟩ := s2.1.pass γ.toAuxStruct77 s1 hi aux_sym_5336
  obtain ⟨j', d, e2, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := s2.1.pass γ.toAuxStruct77 s1 (aux_ne_zero_lem_1050 e hi) (aux_mem_lem_1490 e aux_sym_5336)
  have e' : H.wt i' + H.wt j' = 0 := by rw [e1, e2, ← map_add, e, map_zero]
  by_cases f : 0 < H.wt i' ⬝ᵥ ν ∨ ¬IsUnit (c * a)
  · exact ⟨0, _, ⟨s, ⟨s1, w, s2⟩, _, aux_sym_5952 _ _ p1 p2 f u hu, rfl⟩, by rw [aux_eq_lem_213, one_mul, ← mul_assoc, aux_sym_838, mul_assoc]⟩
  obtain ⟨f1, f2⟩ := not_or.1 f
  obtain ⟨p, up, r⟩ := γ.aux_eq_lem_8010 (A := ⊤) hi aux_sym_5336 e
  obtain ⟨b, hb⟩ := (up.mul (isUnit_of_mul_isUnit_right (not_not.1 f2))).exists_right_inv
  obtain ⟨s', r1, r2⟩ := r a trivial (-b) trivial (by linear_combination -hb)
  refine ⟨- -b, _, ⟨_, aux_sym_3053.mul r1 ⟨s1, w, s2⟩, _, aux_sym_5952 j' (d * - -b) aux_sym_1323 aux_sym_1492 (Or.inl (by have := hν i' p1 p2; rw [aux_eq_lem_16109 e']; omega))
    u hu, rfl⟩, ?_⟩
  rw [r2, mul_assoc, ← mul_assoc (x H j _) s, aux_sym_4257]
  simp only [mul_assoc]
section
variable {k : Type} [Field k] (γ : AuxNs1249 H k) {g : aux_sym_5046 n k}
include γ
theorem AuxNs1249.aux_sym_10505 (hμ : aux_sym_7723 H Λ μ) (hν : aux_sym_7723 H Λ ν) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ aux_sym_10408 H Λ ⊤ μ, ∃ s ∈ aux_sym_3053 H Λ ⊤, ∃ u' ∈ aux_sym_10408 H Λ ⊤ ν, g = u * s * u' :=
  γ.aux_eq_lem_8754 hμ hν (J := {y | y ∈ aux_sym_10408 H Λ (⊤ : Subring k) ν}) (one_mem (aux_sym_10408 H Λ ⊤ ν)) (fun i a _ b c y hy => c.elim
    (fun c => mul_mem (aux_mem_lem_2095 (A := ⊤) b c trivial) hy) fun c => by
    rwa [not_not.1 (mt isUnit_iff_ne_zero.2 c), aux_eq_lem_213, one_mul]) hg
theorem AuxNs1249.aux_mem_lem_177 (h : g ∈ N H Λ ⊤) : g ∈ aux_sym_3053 H Λ ⊤ := by
  obtain ⟨g', a, e⟩ := aux_lem_3476 γ.toAuxStruct77 h.1
  obtain ⟨u, b, s, ⟨c, w, d, d'⟩, u', f, rfl⟩ := γ.aux_sym_10505 (aux_sym_6287 γ.aux_sym_8325) (aux_sym_6287 γ.aux_sym_8325) a
  obtain ⟨v, v1, v2⟩ := aux_lem_11867 γ.toAuxStruct77 b
  rw [γ.aux_sym_1626 (aux_lem_5962 γ.toAuxStruct77 a) (aux_eq_lem_9390 γ.toAuxStruct77 h e) c d v1 f (by rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 v2, one_mul])] at e
  exact ⟨h.1, _, d.aux_decl_130 (mul_eq_one_comm.1 e), d'.aux_decl_130⟩
end
theorem AuxNs1249.aux_decl_310 (γ : AuxNs1249 H R) (h2 : IsUnit (2 : A)) (a : g ∈ G H Λ A) (b : g' ∈ G H Λ A) (h : aux_sym_87 H w g) (h' : aux_sym_87 H w g') :
    ∃ t ∈ T H A, g = g' * t := by
  obtain ⟨r, r1, r2⟩ := aux_lem_3476 γ.toAuxStruct77 b
  obtain ⟨s, -, s2⟩ := aux_lem_3476 γ.toAuxStruct77 (mul_mem r1 a)
  exact ⟨r * g, γ.tor (aux_lem_5962 γ.toAuxStruct77 (mul_mem r1 a)) s2 (h.aux_sym_76 (h'.aux_decl_130 r2)) fun i => aux_mem_lem_2079 h2 (mul_mem r1 a) i i,
    by rw [← mul_assoc, r2, one_mul]⟩
theorem AuxNs1249.aux_lem_184 [Nontrivial R] (γ : AuxNs1249 H R) (h2 : IsUnit (2 : A)) : ∃ r : (Fin n → Fin n) → aux_sym_5046 n R, (∀ f, r f ∈ aux_sym_3053 H Λ A) ∧
    ∀ g ∈ aux_sym_3053 H Λ A, ∃ f, ∃ t ∈ T H A, g = r f * t := by
  let Q : (Fin n → Fin n) → aux_sym_5046 n R → Prop := fun f g => g ∈ G H Λ A ∧ ∃ w, (aux_sym_87 H w g ∧ AuxNs6635 H Λ w) ∧ ∀ j, H.wt (f j) = w (H.wt j)
  have : ∀ f, ∃ r ∈ aux_sym_3053 H Λ A, (∃ g, Q f g) → Q f r := fun f => by
    by_cases h : ∃ g, Q f g
    · obtain ⟨g, a, w, b, c⟩ := h
      exact ⟨g, ⟨a, w, b⟩, fun _ => ⟨a, w, b, c⟩⟩
    · exact ⟨1, aux_sym_3053.tor (one_mem _), fun z => (h z).elim⟩
  choose r r1 r2 using this
  refine ⟨r, r1, fun g ⟨a, w, b⟩ => ?_⟩
  choose f hf using b.1.ex γ.toAuxStruct77 a
  obtain ⟨aux_sym_1323, aux_sym_6643, aux_sym_1492, aux_sym_4257⟩ := r2 f ⟨g, a, w, b, fun j => (hf j).1⟩
  exact ⟨f, γ.aux_decl_310 h2 a aux_sym_1323 (fun s t z => b.1 s t (by rwa [← (hf t).1, aux_sym_4257])) aux_sym_1492.1⟩

theorem aux_lem_7789 : subringFinsetCardDef := fun n l H σ => by
  classical
  obtain ⟨c, hc⟩ := aux_lem_11270 σ
  refine ⟨c + n ^ n + 1, by omega, fun Λ k _ ok => ?_⟩
  have γ := hc _ (by omega) k ok.unit'
  refine ⟨fun g hg => ?_, fun w a w' b u p u' q e => ?_, ?_⟩
  · obtain ⟨u, a, s, b, r⟩ := γ.aux_sym_10505 (aux_sym_6287 σ) (aux_sym_6287 σ) hg
    exact ⟨u, a, s, aux_sym_3053.N γ.toAuxStruct77 b, r⟩
  · obtain ⟨a1, _, a2, -⟩ := γ.aux_mem_lem_177 a
    obtain ⟨aux_sym_8407, _, aux_sym_6691, -⟩ := γ.aux_mem_lem_177 b
    exact γ.aux_sym_1626 (aux_lem_5962 γ.toAuxStruct77 a1) (by simpa only [map_zero] using a2.aux_sym_1814 0) aux_sym_8407 aux_sym_6691 p q e
  · obtain ⟨r, r1, r2⟩ := γ.aux_lem_184 (Λ := Λ) (hc _ (by omega) _ ok.aux_sym_303).two
    refine ⟨Finset.univ.image r, Finset.card_image_le.trans (by simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; omega),
      fun g hg => ?_, fun g hg => ?_⟩
    · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hg
      exact aux_sym_3053.N γ.toAuxStruct77 (r1 f)
    · obtain ⟨f, t⟩ := r2 g (γ.aux_mem_lem_177 hg)
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ f), t⟩

end aux_sym_6671.aux_sym_5566.aux_sym_10
