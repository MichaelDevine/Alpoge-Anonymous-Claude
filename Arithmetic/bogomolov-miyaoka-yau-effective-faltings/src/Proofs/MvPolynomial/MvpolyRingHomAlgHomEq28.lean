import Proofs.General.AuxLemmas735

noncomputable section

namespace aux_sym_5167.AuxNs4944

open aux_sym_5167.AuxNs4562

namespace AuxNs3993

open MvPolynomial aux_sym_5167.V.aux_sym_956

section Poly

variable {L A σ : Type} [Field L] [Field A] [Algebra L A]

theorem aeval_eq_lem_95 (c : A) (x : σ → A) (d : σ →₀ ℕ) (a : L) :
    aeval (c • x) (monomial d a) = c ^ d.degree * aeval x (monomial d a) := by
  simp only [aeval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finsupp.prod_mul]
  have h : (d.prod fun _ k => c ^ k) = c ^ d.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [h]; ring

theorem aeval_eq_of_mvpoly_lem_114 {G : MvPolynomial σ L} {e : ℕ} (hG : G.IsHomogeneous e)
    (c : A) (x : σ → A) : aeval (c • x) G = c ^ e * aeval x G := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aeval_eq_lem_95, Finsupp.degree_apply, ← hG.degree_eq_sum_deg_support hd]

def hom (b : σ) (e : ℕ) (P : MvPolynomial σ L) : MvPolynomial σ L :=
  ∑ d ∈ P.support, monomial (d + Finsupp.single b (e - d.degree)) (P.coeff d)

theorem aux_le_lem_68 {P : MvPolynomial σ L} {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    d.degree ≤ P.totalDegree := le_totalDegree hd

theorem of_mvpoly_lem_458 (b : σ) {e : ℕ} {P : MvPolynomial σ L} (h : P.totalDegree ≤ e) :
    (hom b e P).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun d hd => isHomogeneous_monomial _ (by
    rw [map_add, Finsupp.degree_single]
    have := aux_le_lem_68 hd
    omega)

theorem aeval_eq_of_mvpoly_lem_179 (b : σ) {e : ℕ} {P : MvPolynomial σ L} (h : P.totalDegree ≤ e) (x : σ → A)
    (hb : x b ≠ 0) : aeval x (hom b e P) = x b ^ e * aeval ((x b)⁻¹ • x) P := by
  conv_rhs => rw [P.as_sum]
  simp only [hom, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aeval_eq_lem_95]
  obtain ⟨k, hk⟩ : ∃ k, e = d.degree + k := ⟨e - d.degree, by have := aux_le_lem_68 hd; omega⟩
  subst hk
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), Nat.add_sub_cancel_left, pow_add, inv_pow]
  field_simp

end Poly

section AuxStruct121

variable {L K : Type} [Field L] [Field K] [Algebra L K] (X : AuxNs400 L K) (b : Fin (X.M + 1))
  (u : Fin (X.M + 1) → L)

def aux_sym_3200 : Prop := ∀ P Q : MvPolynomial (Fin (X.M + 1)) L,
  aeval (fun a => X.x a / X.x b) P = aeval (fun a => X.x a / X.x b) Q → aeval u P = aeval u Q

theorem aux_sym_5640 {a : K} :
    a ∈ X.aux_sym_7565 b ↔ ∃ P : MvPolynomial (Fin (X.M + 1)) L, aeval (fun i => X.x i / X.x b) P = a := by
  rw [AuxNs400.aux_sym_7565, Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range]

def mvpolyAevalDef_108 (a : K) : L := by
  classical
  exact if h : ∃ P : MvPolynomial (Fin (X.M + 1)) L, aeval (fun i => X.x i / X.x b) P = a then
    aeval u h.choose else 0

variable {X b u}

theorem aeval_eq_of_mvpoly_lem_160 (h_step_40688 : aux_sym_3200 X b u) {P : MvPolynomial (Fin (X.M + 1)) L} {a : K}
    (hP : aeval (fun i => X.x i / X.x b) P = a) : mvpolyAevalDef_108 X b u a = aeval u P := by
  have h : ∃ P : MvPolynomial (Fin (X.M + 1)) L, aeval (fun i => X.x i / X.x b) P = a := ⟨P, hP⟩
  rw [mvpolyAevalDef_108, dite_eq_left_of_eq_true (eq_true h)]
  exact h_step_40688 _ _ (h.choose_spec.trans hP.symm)

variable (X b u) in
def aux_decl_26 (h_step_40688 : aux_sym_3200 X b u) : X.aux_sym_7565 b →ₐ[L] L where
  toFun s := mvpolyAevalDef_108 X b u s
  map_one' := by simpa using aeval_eq_of_mvpoly_lem_160 h_step_40688 (P := 1) (a := 1) (by simp)
  map_mul' s t := by
    obtain ⟨P, hP⟩ := (aux_sym_5640 X b).1 s.2
    obtain ⟨Q, hQ⟩ := (aux_sym_5640 X b).1 t.2
    rw [Subalgebra.coe_mul, aeval_eq_of_mvpoly_lem_160 h_step_40688 (P := P * Q) (by rw [map_mul, hP, hQ]), aeval_eq_of_mvpoly_lem_160 h_step_40688 hP,
      aeval_eq_of_mvpoly_lem_160 h_step_40688 hQ, map_mul]
  map_zero' := by simpa using aeval_eq_of_mvpoly_lem_160 h_step_40688 (P := 0) (a := 0) (by simp)
  map_add' s t := by
    obtain ⟨P, hP⟩ := (aux_sym_5640 X b).1 s.2
    obtain ⟨Q, hQ⟩ := (aux_sym_5640 X b).1 t.2
    rw [Subalgebra.coe_add, aeval_eq_of_mvpoly_lem_160 h_step_40688 (P := P + Q) (by rw [map_add, hP, hQ]), aeval_eq_of_mvpoly_lem_160 h_step_40688 hP,
      aeval_eq_of_mvpoly_lem_160 h_step_40688 hQ, map_add]
  commutes' c := by
    rw [Subalgebra.coe_algebraMap, aeval_eq_of_mvpoly_lem_160 h_step_40688 (P := C c) (by rw [aeval_C])]
    simp

variable (X b u) in
def aux_decl_50 (h_step_40688 : aux_sym_3200 X b u) : PrimeSpectrum (X.aux_sym_7565 b) :=
  ⟨RingHom.ker (aux_decl_26 X b u h_step_40688), RingHom.ker_isPrime _⟩

theorem aux_lem_10996 (h_step_40688 : aux_sym_3200 X b u) : (aux_decl_50 X b u h_step_40688).asIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (aux_decl_26 X b u h_step_40688) fun c =>
    ⟨algebraMap L _ c, (aux_decl_26 X b u h_step_40688).commutes c⟩

theorem aux_iff_lem_2026 (h_step_40688 : aux_sym_3200 X b u) {r : K} : r ∈ X.aux_sym_5398 b (aux_decl_50 X b u h_step_40688) ↔
    ∃ P S : MvPolynomial (Fin (X.M + 1)) L, aeval u S ≠ 0 ∧
      aeval (fun i => X.x i / X.x b) S * r = aeval (fun i => X.x i / X.x b) P := by
  constructor
  · rintro ⟨s, hs, hsr⟩
    obtain ⟨S, hS⟩ := (aux_sym_5640 X b).1 s.2
    obtain ⟨P, hP⟩ := (aux_sym_5640 X b).1 hsr
    refine ⟨P, S, fun h0 => hs ?_, by rw [hS, hP]⟩
    change mvpolyAevalDef_108 X b u s = 0
    rw [aeval_eq_of_mvpoly_lem_160 h_step_40688 hS, h0]
  · rintro ⟨P, S, hS, h⟩
    refine ⟨⟨_, (aux_sym_5640 X b).2 ⟨S, rfl⟩⟩, fun h0 => hS ?_, ?_⟩
    · have h1 : mvpolyAevalDef_108 X b u (aeval (fun i => X.x i / X.x b) S) = 0 := h0
      rwa [aeval_eq_of_mvpoly_lem_160 h_step_40688 rfl] at h1
    · change aeval (fun i => X.x i / X.x b) S * r ∈ X.aux_sym_7565 b
      exact h ▸ (aux_sym_5640 X b).2 ⟨P, rfl⟩

variable (X b u) in
def aux_sym_4379 (r : K) : L := by
  classical
  exact if h : ∃ aux_sym_4958 : MvPolynomial (Fin (X.M + 1)) L × MvPolynomial (Fin (X.M + 1)) L,
      aeval u aux_sym_4958.2 ≠ 0 ∧
        aeval (fun i => X.x i / X.x b) aux_sym_4958.2 * r = aeval (fun i => X.x i / X.x b) aux_sym_4958.1
    then aeval u h.choose.1 / aeval u h.choose.2 else 0

theorem aeval_eq_of_mvpoly_lem_85 (h_step_40688 : aux_sym_3200 X b u) {r : K} {P S : MvPolynomial (Fin (X.M + 1)) L}
    (hS : aeval u S ≠ 0)
    (h : aeval (fun i => X.x i / X.x b) S * r = aeval (fun i => X.x i / X.x b) P) :
    aux_sym_4379 X b u r = aeval u P / aeval u S := by
  have h' : ∃ aux_sym_4958 : MvPolynomial (Fin (X.M + 1)) L × MvPolynomial (Fin (X.M + 1)) L,
      aeval u aux_sym_4958.2 ≠ 0 ∧
        aeval (fun i => X.x i / X.x b) aux_sym_4958.2 * r = aeval (fun i => X.x i / X.x b) aux_sym_4958.1 :=
    ⟨(P, S), hS, h⟩
  rw [aux_sym_4379, dite_eq_left_of_eq_true (eq_true h')]
  obtain ⟨hS', h2⟩ := h'.choose_spec
  have key := h_step_40688 (h'.choose.2 * P) (S * h'.choose.1) (by
    simp only [map_mul]; rw [← h, ← h2]; ring)
  simp only [map_mul] at key
  rw [div_eq_div_iff hS' hS]
  linear_combination -key

variable (X b u) in
def ev (h_step_40688 : aux_sym_3200 X b u) : aux_decl_367 (aux_decl_50 X b u h_step_40688) →ₐ[L] L where
  toFun r := aux_sym_4379 X b u r
  map_one' := by
    rw [OneMemClass.coe_one, aeval_eq_of_mvpoly_lem_85 h_step_40688 (P := 1) (S := 1) (by simp) (by simp)]
    simp
  map_mul' r t := by
    obtain ⟨P, S, hS, h⟩ := (aux_iff_lem_2026 h_step_40688).1 r.2
    obtain ⟨Q, T, hT, h'⟩ := (aux_iff_lem_2026 h_step_40688).1 t.2
    rw [MulMemClass.coe_mul, aeval_eq_of_mvpoly_lem_85 h_step_40688 hS h, aeval_eq_of_mvpoly_lem_85 h_step_40688 hT h',
      aeval_eq_of_mvpoly_lem_85 h_step_40688 (P := P * Q) (S := S * T) (by rw [map_mul]; exact mul_ne_zero hS hT)
        (by simp only [map_mul]
            linear_combination (aeval (fun i => X.x i / X.x b) T * (t : K)) * h +
          aeval (fun i => X.x i / X.x b) P * h')]
    rw [map_mul, map_mul, div_mul_div_comm]
  map_zero' := by
    rw [ZeroMemClass.coe_zero, aeval_eq_of_mvpoly_lem_85 h_step_40688 (P := 0) (S := 1) (by simp) (by simp)]
    simp
  map_add' r t := by
    obtain ⟨P, S, hS, h⟩ := (aux_iff_lem_2026 h_step_40688).1 r.2
    obtain ⟨Q, T, hT, h'⟩ := (aux_iff_lem_2026 h_step_40688).1 t.2
    rw [AddMemClass.coe_add, aeval_eq_of_mvpoly_lem_85 h_step_40688 hS h, aeval_eq_of_mvpoly_lem_85 h_step_40688 hT h',
      aeval_eq_of_mvpoly_lem_85 h_step_40688 (P := T * P + S * Q) (S := S * T) (by rw [map_mul]; exact mul_ne_zero hS hT)
        (by simp only [map_mul, map_add]; linear_combination aeval (fun i => X.x i / X.x b) T * h +
          aeval (fun i => X.x i / X.x b) S * h')]
    simp only [map_mul, map_add]
    field_simp
  commutes' c := by
    change aux_sym_4379 X b u (algebraMap L K c) = c
    rw [aeval_eq_of_mvpoly_lem_85 h_step_40688 (P := C c) (S := 1) (by simp) (by simp)]
    simp

end AuxStruct121

theorem aux_decl_21 : auxDef_9320 := by
  intro cp L K _ _ _ X y b hy hb
  have h_step_40688 : aux_sym_3200 X b (fun a => y a / y b) := fun P Q h =>
    sub_eq_zero.1 (by simpa [map_sub] using cp L K X y b (P - Q) hy hb (by simp [map_sub, h]))
  have hx : (fun a => X.x a / X.x b) = (X.x b)⁻¹ • X.x := by
    funext a; simp [div_eq_inv_mul]
  have h_step_17688 : (fun a => y a / y b) = (y b)⁻¹ • y := by
    funext a; simp [div_eq_inv_mul]
  have hxb := X.x_ne b
  refine ⟨aux_decl_50 X b _ h_step_40688, ev X b _ h_step_40688, aux_lem_10996 h_step_40688, fun r v => ⟨?_, ?_⟩⟩
  · rintro ⟨G, H, e, hG, hH, h_step_26561, hr, aux_sym_6589⟩
    have h_step_26563 : aeval (fun a => y a / y b) H ≠ 0 := by
      rw [h_step_17688, aeval_eq_of_mvpoly_lem_114 hH]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb)) h_step_26561
    have h_step_39941 : aeval X.x H ≠ 0 := by
      intro h0
      apply h_step_26563
      have := h_step_40688 H 0 (by rw [hx, aeval_eq_of_mvpoly_lem_114 hH, h0, mul_zero, map_zero])
      simpa using this
    have hrel : aeval (fun a => X.x a / X.x b) H * r = aeval (fun a => X.x a / X.x b) G := by
      rw [hx, aeval_eq_of_mvpoly_lem_114 hH, aeval_eq_of_mvpoly_lem_114 hG, hr]
      field_simp
    refine ⟨(aux_iff_lem_2026 h_step_40688).2 ⟨G, H, h_step_26563, hrel⟩, ?_⟩
    change aux_sym_4379 X b _ r = v
    rw [aeval_eq_of_mvpoly_lem_85 h_step_40688 h_step_26563 hrel, aux_sym_6589, h_step_17688, aeval_eq_of_mvpoly_lem_114 hH,
      aeval_eq_of_mvpoly_lem_114 hG]
    have : (y b)⁻¹ ^ e ≠ 0 := pow_ne_zero _ (inv_ne_zero hb)
    field_simp
  · rintro ⟨h, aux_sym_398⟩
    obtain ⟨P, S, hS, hrel⟩ := (aux_iff_lem_2026 h_step_40688).1 h
    have h_step_33668 : aux_sym_4379 X b _ r = v := aux_sym_398
    rw [aeval_eq_of_mvpoly_lem_85 h_step_40688 hS hrel] at h_step_33668
    set e := max P.totalDegree S.totalDegree
    have hPe : P.totalDegree ≤ e := le_max_left _ _
    have h_step_35753 : S.totalDegree ≤ e := le_max_right _ _
    have h_step_15048 : aeval (fun a => X.x a / X.x b) S ≠ 0 := by
      intro h0
      apply hS
      have := h_step_40688 S 0 (by rw [h0, map_zero])
      simpa using this
    refine ⟨hom b e P, hom b e S, e, of_mvpoly_lem_458 b hPe, of_mvpoly_lem_458 b h_step_35753, ?_, ?_, ?_⟩
    · rw [aeval_eq_of_mvpoly_lem_179 b h_step_35753 y hb, ← h_step_17688]
      exact mul_ne_zero (pow_ne_zero _ hb) hS
    · rw [aeval_eq_of_mvpoly_lem_179 b hPe X.x hxb, aeval_eq_of_mvpoly_lem_179 b h_step_35753 X.x hxb, ← hx, ← hrel]
      field_simp
    · rw [aeval_eq_of_mvpoly_lem_179 b hPe y hb, aeval_eq_of_mvpoly_lem_179 b h_step_35753 y hb, ← h_step_17688, ← h_step_33668]
      field_simp

end AuxNs3993

theorem AuxNs3993 : auxDef_9320 :=
  AuxNs3993.aux_decl_21

end aux_sym_5167.AuxNs4944
