import Proofs.PowerSeries.PowerSeriesMatrixIdealEq
import Proofs.Matrix.MatrixIdealCoprime2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_6424
open Matrix X MvPowerSeries
section
variable {n l p m N : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A R : Type} [CommRing A] [CommRing R]
  {φ : A →+* A} {G G' G₁ aux_sym_3778 Γ c c' s : aux_sym_5046 n A}
theorem AuxStruct77.low (E : AuxStruct77 H μ A) (P : AuxNs4262 p A) (L' : Lift p φ) (r : auxDef_5292 p A) (w₁ : aux_sym_1456 p H μ Λ G₁) (w : aux_sym_1456 p H μ Λ G) (h : AuxNs4985 φ G₁ G c)
    (i j : Fin n) (q : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ) : (p : A) ∣ c i j := aux_sym_27 L' r (by
  obtain ⟨g, -, rfl⟩ := w
  obtain ⟨g₀, g1, rfl⟩ := w₁
  have e : aux_sym_2935 p H μ A * (g * c * g₀⁻¹) = c.map φ * aux_sym_2935 p H μ A := by
    rw [← mul_assoc, ← mul_assoc, h, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (det_lem_27 g1)]
  have e := congrFun₂ e i j
  have := abs_le.1 (E.w i); have := abs_le.1 (E.w j)
  obtain ⟨d, hd⟩ : ∃ d, (1 - H.wt i ⬝ᵥ μ).toNat = (1 - H.wt j ⬝ᵥ μ).toNat + (d + 1) :=
    ⟨(H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ - 1).toNat, by omega⟩
  rw [aux_sym_2935, diagonal_mul, mul_diagonal, hd, pow_add, mul_assoc, mul_comm (c.map φ i j), pow_succ', mul_assoc] at e
  exact ⟨_, ((P.1.pow _).left e).symm⟩)
theorem AuxStruct77.aux_sym_10975 (E : AuxStruct77 H μ A) (P : AuxNs4262 p A) (L' : Lift p φ) (r : auxDef_5292 p A) (w₁ : aux_sym_1456 p H μ Λ G₁) (w : aux_sym_1456 p H μ Λ G) (h : AuxNs4985 φ G₁ G c)
    (a : IsUnit c.det) (u : IsUnit (aux_decl_814 H μ G)) : IsUnit (aux_decl_814 H μ G₁) := by
  have z : ∀ v, (p : A) ∣ v → Ideal.Quotient.mk (Ideal.span {(p : A)}) v = 0 := fun v d =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 d)
  have m := fun M => aux_eq_lem_6005 (H := H) (μ := μ) (X' := M) (Y := c.map (Ideal.Quotient.mk (Ideal.span {(p : A)}))) fun j b s t =>
    z _ (E.low P L' r w₁ w h j b (by have := abs_le.1 (E.w j); omega))
  have e := congrArg (fun M => aux_decl_814 H μ (M.map (Ideal.Quotient.mk (Ideal.span {(p : A)})))) h
  have o := m (c⁻¹.map (Ideal.Quotient.mk _))
  rw [← Matrix.map_mul, nonsing_inv_mul _ a, aux_lem_17408, aux_decl_814, submatrix_one _ Subtype.val_injective, det_one, map_one] at o
  obtain ⟨g, -, rfl⟩ := w₁
  simp only [Matrix.map_mul (L := G), Matrix.map_mul (L := c.map φ), m] at e
  rw [aux_eq_lem_6005 (Y := (aux_sym_2935 p H μ A * g).map (Ideal.Quotient.mk _)) fun j b s t => z _ (by
    have := abs_le.1 (E.w j)
    rw [aux_sym_2935, diagonal_mul]; exact (dvd_pow_self _ (by omega)).mul_right _), aux_lem_17408 (G := _ * g)] at e
  exact aux_sym_9398 ((Ideal.span_singleton_le_iff_mem _).2 (aux_sym_211 P)) (isUnit_of_mul_isUnit_right
    (e ▸ (aux_sym_5060 u _).mul (isUnit_of_mul_isUnit_right (o ▸ isUnit_one))))
theorem conj {ψ : aux_sym_4890 m A →+* aux_sym_4890 m A} (e : ψ.comp C = C.comp φ) (a : auxDef_3608 H Λ c) (a' : auxDef_3608 H Λ c') (b : auxDef_3608 H Λ s)
    (d : c * aux_sym_2935 p H μ A = aux_sym_2935 p H μ A * s) (h : AuxNs4985 φ G₁ G c) (h' : AuxNs4985 φ aux_sym_3778 G' c') {U U' V : aux_sym_5046 n (aux_sym_4890 m A)}
    (q : AuxNs4853 p H μ Λ ψ G G' Γ U U' V) : ∃ S S', AuxNs4853 p H μ Λ ψ G₁ aux_sym_3778 (c'⁻¹ * Γ * c) S S' ((c'.map C)⁻¹ * V * c.map C) ∧
      AuxNs4985 ψ S U (c.map C) ∧ AuxNs4985 ψ S' U' (c'.map C) := by
  obtain ⟨g, α, α', β, β', rfl, k, e1, e2, rfl, aux_sym_7858, rfl⟩ := q
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at k
  have as : ∀ {a b c d : aux_sym_5046 n (aux_sym_4890 m A)}, a * b = c * d → ∀ X, a * (b * X) = c * (d * X) := fun e X => by rw [← mul_assoc, e, mul_assoc]
  have t : ∀ (u : aux_sym_5046 n (aux_sym_4890 m A)) (c : aux_sym_5046 n A), auxDef_3608 H Λ c → auxDef_3608 H Λ u ∧ u.map constantCoeff = 1 →
      auxDef_3608 H Λ ((c.map C)⁻¹ * u * c.map C) ∧ ((c.map C)⁻¹ * u * c.map C).map constantCoeff = 1 := fun u c a b =>
    ⟨aux_lem_31527 (aux_lem_31527 (aux_lem_28887 (of_ring_hom_lem_48 a _)) b.1) (of_ring_hom_lem_48 a _), by
      rw [Matrix.map_mul, Matrix.map_mul, b.2, mul_one, ← aux_lem_25977 (det_lem_27 a)]; exact nonsing_inv_mul _ (det_lem_27 a)⟩
  have d0 := congrArg (·.map φ) d
  have d1 := congrArg (·.map (C : A →+* aux_sym_4890 m A)) d
  have d2 := congrArg (·.map ψ) d1
  have d3 : (s.map φ).map C = (s.map C).map ψ := (congrArg (fun f : A →+* aux_sym_4890 m A => s.map f) e).symm
  have aux_sym_5663 := (nonsing_inv_mul_cancel_left _ _ (det_lem_27 (of_ring_hom_lem_48 (of_ring_hom_lem_48 a' C) ψ))).symm.trans (congrArg (_ * ·) (aux_decl_902 h' C e).symm)
  simp only [Matrix.map_mul, eq_of_ring_hom_lem_222] at d0 d1 d2
  have h_step_21217 := as e2
  simp only [mul_assoc] at h_step_21217
  refine ⟨_, ((c'.map C).map ψ)⁻¹ * U' * c'.map C, ⟨(s.map φ)⁻¹ * g * c, _, _, _, _, (of_ring_hom_lem_48 a φ).1.1.mul_left_cancel (by
    rw [← h, ← mul_assoc, d0, mul_assoc _ (s.map φ), mul_assoc _ g, mul_assoc _ g, mul_nonsing_inv_cancel_left _ _ (det_lem_27 (of_ring_hom_lem_48 b φ))]),
    Set.forall_mem_insert.2 ⟨t _ c a k.1, Set.forall_mem_insert.2 ⟨t _ c' a' k.2.1, Set.forall_mem_insert.2 ⟨t _ s b k.2.2.1,
      Set.forall_mem_singleton.2 (t _ c' a' k.2.2.2)⟩⟩⟩, ?_, ?_, rfl, ?_, ?_⟩, ?_, ?_⟩ <;>
  simp only [AuxNs4985, Matrix.map_mul, aux_lem_25977 (det_lem_27 a'), aux_lem_25977 (det_lem_27 (of_ring_hom_lem_48 b φ)), aux_lem_25977 (det_lem_27 (of_ring_hom_lem_48 b C)), d3, aux_sym_5663, Matrix.mul_inv_rev,
    nonsing_inv_nonsing_inv _ (det_lem_27 (of_ring_hom_lem_48 (of_ring_hom_lem_48 b C) ψ)), mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_lem_27 (of_ring_hom_lem_48 a C)),
    mul_nonsing_inv_cancel_left _ _ (det_lem_27 (of_ring_hom_lem_48 a' C)), mul_nonsing_inv_cancel_left _ _ (det_lem_27 (of_ring_hom_lem_48 b C)),
    mul_nonsing_inv_cancel_left _ _ (det_lem_27 (of_ring_hom_lem_48 (of_ring_hom_lem_48 b C) ψ)), mul_nonsing_inv_cancel_left _ _ (det_lem_27 (of_ring_hom_lem_48 (of_ring_hom_lem_48 a' C) ψ)),
    as e1, h_step_21217, as aux_sym_7858, d1, as d1, as d2]
theorem of_ideal_lem_114 (h : (Ideal.span {(p : A)}).IsMaximal) : auxDef_5292 p A := fun _ d =>
  Ideal.mem_span_singleton.1 (h.isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 d))
theorem of_ring_hom_lem_166 {τ : A →+* R} (s : aux_sym_305 p τ) (h : auxDef_5292 p R) : auxDef_5292 p A := fun v d => s v (h _ (by simpa using map_dvd τ d))
end

variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L N : ℕ} {κ : aux_sym_5046 D.n (aux_sym_1633 p)} {A : Type} [CommRing A]
theorem ring_hom_eq_lem_80 (b h : aux_sym_5046 e.s.N e.K) (c : aux_sym_5046 e.s.N e.W) (N : ℕ) :
    e.aux_sym_6220 b N (h * c.map e.W.subtype) = e.aux_sym_6220 b N h * (c.map (e.ringHomDef_149 ^ N : _ →+* _)).map e.W.subtype := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Loc.aux_sym_6220, Loc.aux_sym_6220, ih, Matrix.map_mul, ← mul_assoc, ← aux_eq_lem_6453]; rfl
namespace AuxNs6684
variable (J : AuxNs6684 e) {a a' : AuxNs6498.AuxStruct121 e.w 𝒞 e.s (3 * L)} (ha : a ∈ e.𝒜 _) (ha' : a' ∈ e.𝒜 _) {j : e.W →+* A}
include J ha'
theorem of_ideal_lem_46 (P : AuxNs4262 p A) {x x' x₂ Γ Y} (h : aux_decl_878 a a' N κ j x x' Γ) (t : idealRingHomDef_20 a' (Ideal.span {(p : A)}) x' x₂ Y) :
    aux_decl_878 a a' N κ j x x₂ (Y * Γ) := by
  obtain ⟨z, Z, u, s⟩ := h
  have m := aux_decl_537 (aux_lem_33138 (t (.id _)).1) (u (.id _)).1
  obtain ⟨Y', t'⟩ := J.aux_exists_lem_380 ha' (J.aux_decl_266 P) m
  exact ⟨z, Y', t', by rw [← mul_assoc, J.aux_eq_lem_14547 ha' (J.aux_decl_266 P) (u (.id _)).1 (J.of_ideal_lem_26 ha' (J.aux_decl_266 P) (t (.id _)).1 t m t') u]; exact s⟩
include ha
theorem aux_lem_25517 (ok : aux_decl_714 e) (c : L.Coprime p) (m : κ ∈ aux_sym_8795 D p 3) {φ : A →+* A} (t : AuxNs790 e j φ) {G G' Γ x x₂ Y x' k'}
    (pr : Pair p e.H e.μ ⊤ φ N G G' Γ) (u : IsUnit (aux_decl_814 e.H e.μ G)) (u' : IsUnit (aux_decl_814 e.H e.μ G')) (b : AuxNs3051 e a φ x G)
    (F' : ringHomDef_135 a' φ (G'.map (φ ^ N : A →+* A)) x' k') (y : idealRingHomDef_20 a (Ideal.span {(p : A)}) x x₂ Y)
    (h : aux_decl_878 a a' N κ j x x' (k'⁻¹ * aux_sym_7757 φ G Γ N)) : aux_decl_878 a a' N κ j x₂ x' (k'⁻¹ * aux_sym_7757 φ G Γ N * Y⁻¹) := by
  obtain ⟨φ₀, l₀, b⟩ := b
  have o := aux_sym_10933.aux_lem_7800 e ha l₀
  obtain ⟨aux_sym_2778, y2⟩ := J.aux_lem_20795 ha (J.aux_decl_266 t.1) (y φ₀).1 y
  obtain ⟨Z, ⟨z, f⟩, -⟩ := (J.aux_sym_1573 t.1).exists_of_ideal_lem t.1.1 (aux_sym_211 t.1) aux_sym_2778 fun s v q => by
    simpa [one_apply_ne (ne_of_apply_ne (e.H.wt · ⬝ᵥ e.μ) q.ne), Ideal.mem_span_singleton] using y2 s v
  obtain ⟨h_step_21536, φ', l', f1, f2⟩ := (J.aux_sym_1486 p 0 _ _ J.W.hp.1 t.1 t.2.1).2.2.2.2.2.2.2
  have st : aux_sym_305 p (Polynomial.coeToPowerSeries.ringHom (R := A)) := fun q ⟨g, d⟩ => map_natCast (Polynomial.C : A →+* _) p ▸
    (Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun k => ⟨PowerSeries.coeff k g, (Polynomial.coeff_coe q k).symm.trans
      ((congrArg _ d).trans (by rw [← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul]))⟩
  have e0 : φ'.comp Polynomial.coeToPowerSeries.ringHom = Polynomial.coeToPowerSeries.ringHom.comp
      (Polynomial.eval₂RingHom (Polynomial.C.comp φ) (Polynomial.X ^ p)) := Polynomial.ringHom_ext (by simp [f2]) (by simp [f1])
  obtain ⟨B, _, i, ψ, β, β₁, PB, h_step_35810, h_step_33498, -, s₁, aux_sym_3389, aux_sym_2616, aux_sym_8407⟩ := ring_hom_eq_of_prime_lem_2 J.aux_sym_7045 J.W.hp.1 ((Commute.isRegular_iff (Commute.all _)).2
    fun q q' d => Polynomial.coe_injective A (h_step_21536.1.left (by
      have := congrArg Polynomial.coeToPowerSeries.ringHom (show (p : Polynomial A) * q = p * q' from d)
      rwa [map_mul, map_mul, map_natCast] at this)))
    (fun q => Ideal.mem_span_singleton.2 (st _ (by
      rw [map_sub, map_pow]; exact DFunLike.congr_fun e0 q ▸ Ideal.mem_span_singleton.1 (l' _)))) 1 h_step_21536 st e0 (by simp) t.1
    (Polynomial.evalRingHom 1) (by simp)
  obtain ⟨ι, s, h_step_6204, c0, s0, c1, s1⟩ : ∃ (ι : A →+* B) (s : B), ψ.comp ι = ι.comp φ ∧ β.comp ι = PowerSeries.C ∧
      PowerSeries.constantCoeff.comp β s = 0 ∧ β₁.comp ι = .id A ∧ β₁ s = 1 := ⟨i.comp Polynomial.C, i Polynomial.X,
    RingHom.ext fun v => (DFunLike.congr_fun h_step_33498 _).trans (by simp), RingHom.ext fun v => (DFunLike.congr_fun aux_sym_3389 _).trans (by simp),
    (congrArg PowerSeries.constantCoeff (DFunLike.congr_fun aux_sym_3389 Polynomial.X)).trans (by simp), RingHom.ext fun v => (DFunLike.congr_fun aux_sym_8407 _).trans (by simp),
    (DFunLike.congr_fun aux_sym_8407 _).trans (by simp)⟩
  have E := J.aux_sym_1573 PB
  have aux_sym_8628 := of_ring_hom_lem_166 s₁ (power_series_of_ideal_lem t.2.2.2 J.W.hp.1.ne_zero)
  have aux_sym_3952 := (aux_sym_8288.map (S := {s | s ⬝ᵥ e.μ = -1 ∧ s ∈ (⊤ : aux_sym_5566.AuxStruct24 _)}) z ι).smul s
  obtain ⟨K, h_step_42480, aux_sym_7216, aux_sym_10772⟩ : ∃ K : aux_sym_5046 _ B, auxDef_3608 e.H ⊤ K ∧ (∃ V, auxDef_3608 e.H ⊤ V ∧ aux_sym_2935 p e.H e.μ B * V = K * aux_sym_2935 p e.H e.μ B) ∧
      ∀ τ : B →+* A, τ.comp ι = .id A → K.map τ = ex e.H ((p : A) • τ s • Z) := ⟨_, E.aux_lem_4144 (aux_sym_3952.smul p), ⟨_, E.aux_lem_4144 aux_sym_3952, E.aux_eq_lem_1038 aux_sym_3952⟩,
    fun τ q => (E.aux_eq_lem_8174 τ _).trans (congrArg _ (funext fun v => by simpa using congrArg (fun y => (p : A) * (τ s * y)) (DFunLike.congr_fun q (Z v))))⟩
  have pB := aux_lem_410 pr h_step_6204
  have cm : AuxNs4985 ψ ((K.map ψ)⁻¹ * (G.map ι * K)) (G.map ι) K := (mul_nonsing_inv_cancel_left _ _ (det_lem_27 (of_ring_hom_lem_48 h_step_42480 ψ))).symm
  have wn : aux_sym_1456 p e.H e.μ ⊤ ((K.map ψ)⁻¹ * (G.map ι * K)) := by
    obtain ⟨V, v, d⟩ := aux_sym_7216
    obtain ⟨g, g1, q⟩ := pB.wn.1
    have d := congrArg (·.map ψ) d
    simp only [Matrix.map_mul, eq_of_ring_hom_lem_222] at d
    exact ⟨_, aux_lem_31527 (aux_lem_28887 (of_ring_hom_lem_48 v ψ)) (aux_lem_31527 g1 h_step_42480), (of_ring_hom_lem_48 h_step_42480 ψ).1.1.mul_left_cancel (by
      rw [← cm, ← mul_assoc, ← d, mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_lem_27 (of_ring_hom_lem_48 v ψ)), q, mul_assoc])⟩
  obtain ⟨⟨w, k⟩, ⟨F, T, aux_sym_6521, q⟩, -⟩ := J.W.move o PB h_step_35810 aux_sym_8628 (aux_lem_18129 b ι h_step_6204) wn (aux_lem_28887 h_step_42480) (aux_sym_7539 cm (det_lem_27 h_step_42480))
  have aux_sym_1323 : K * k * T = 1 := by rw [mul_assoc, q, mul_nonsing_inv _ (det_lem_27 h_step_42480)]
  have aux_sym_1492 : k⁻¹ = T * K := inv_eq_left_inv (by rw [mul_assoc]; exact mul_eq_one_comm.1 aux_sym_1323)
  have key : ∀ τ : B →+* A, τ.comp ι = .id A → ∀ x₃ Y₃, idealRingHomDef_20 a (Ideal.span {(p : A)}) x x₃ Y₃ → AuxNs6441 e.H e.μ (Y₃ * K.map τ) →
      τ.comp w = x₃ ∧ τ.comp (ι.comp x') = x' ∧ ((k'.map ι)⁻¹ * aux_sym_7757 ψ ((K.map ψ)⁻¹ * (G.map ι * K)) (Γ.map ι * K) N * k).map τ =
        k'⁻¹ * aux_sym_7757 φ G Γ N * Y₃⁻¹ := fun τ d x₃ Y₃ y₃ f₃ => by
    have t' := of_ring_hom_lem_90 aux_sym_6521 τ (aux_sym_5684 τ)
    rw [← RingHom.comp_assoc, d] at t'
    obtain ⟨r1, rfl⟩ := J.W.eq_of_ideal_lem_16 o (J.aux_decl_266 t.1) (det_lem_27 (of_ring_hom_lem_48 h_step_42480 τ)).isRegular t'.1 t' (by
      rw [← Matrix.map_mul, ← aux_sym_1492]; exact aux_decl_667 (aux_lem_100 F.2.1 (det_lem_27 F.1)) τ) (y₃ φ₀).1 (y₃ φ₀) f₃
    refine ⟨r1, by rw [← RingHom.comp_assoc, d]; rfl, ?_⟩
    rw [aux_eq_lem_14343 cm, ← aux_eq_lem_14773 h_step_6204, ← aux_lem_25977 (det_lem_27 (aux_iff_lem_1770.1 F').1), ← mul_assoc, ← Matrix.map_mul, mul_assoc, ← inv_eq_left_inv aux_sym_1323,
      Matrix.map_mul, aux_lem_25977 (isUnit_det_of_left_inverse aux_sym_1323)]
    exact congrArg (fun f : A →+* A => Matrix.map _ f * _) d
  obtain ⟨Y₀, y₀⟩ := J.aux_exists_lem_380 ha (J.aux_decl_266 t.1) (aux_lem_8257 (x := x))
  obtain rfl : Y₀ = 1 := (J.aux_lem_20795 ha (J.aux_decl_266 t.1) aux_lem_8257 y₀).1.1.1.mul_eq_left.1
    (J.aux_eq_lem_14547 ha (J.aux_decl_266 t.1) aux_lem_8257 (J.of_ideal_lem_26 ha (J.aux_decl_266 t.1) aux_lem_8257 y₀ aux_lem_8257 y₀) y₀)
  have c2 : (PowerSeries.constantCoeff.comp β).comp ι = .id A := by rw [RingHom.comp_assoc, c0]; rfl
  obtain ⟨r1, r2, aux_sym_1252⟩ := key _ c2 x 1 y₀ (by
    rw [aux_sym_10772 _ c2, s0, zero_smul, smul_zero, AuxStruct77.aux_eq_lem_5043, mul_one]; exact aux_iff_lem_1697.2 (aux_lem_25459 (aux_sym_233 e.μ).zero_mem _))
  obtain ⟨aux_sym_8663, aux_sym_1726, aux_sym_9842⟩ := key _ c1 x₂ Y y (by rwa [aux_sym_10772 _ c1, s1, one_smul])
  have := of_ring_hom_lem_94 (J.aux_decl_454 (N := N) ok c ha ha' m t (i := ι.comp j) PB h_step_35810 s₁ (by rw [← RingHom.comp_assoc, c0]) f1 f2 aux_sym_2616
    ⟨⟨wn, pB.wn.2⟩, aux_lem_9223 pB.up (aux_lem_9638 h_step_42480), aux_sym_828 cm pB.aux_sym_1126⟩ (E.aux_sym_10975 PB h_step_35810 aux_sym_8628 wn pB.wn.1 cm (det_lem_27 h_step_42480) (aux_sym_5060 u ι)) (aux_sym_5060 u' ι) ⟨φ₀, l₀, F⟩
    (ring_hom_eq_lem_73 h_step_6204 N G' ▸ of_ring_hom_lem_209 F' ι h_step_6204) (by rwa [r1, r2, aux_sym_1252, inv_one, mul_one])) β₁
  rwa [aux_sym_8663, aux_sym_1726, aux_sym_9842, ← RingHom.comp_assoc, c1] at this
omit ha' in
theorem aux_lem_9394 (r : aux_sym_7723 e.toLoc) {G U f k c} (F : ringHomDef_135 a r.φ₁ G f k) (w : aux_sym_1456 p e.H e.μ ⊤ U) (u : auxDef_3608 e.H ⊤ c) (h : AuxNs4985 r.φ₁ U G c) :
    ∃ f' k' Y, ringHomDef_135 a r.φ₁ U f' k' ∧ idealRingHomDef_20 a (Ideal.span {(p : aux_sym_4890 1 e.W)}) f f' Y ∧ c * (k' * Y) = k := by
  obtain ⟨φ₀, l₀, aux_sym_5336, -, G₁, b, q⟩ := F
  obtain ⟨s, ⟨F, Y, t, d⟩, -⟩ := J.W.move (aux_sym_10933.aux_lem_7800 e ha l₀) J.pS (J.aux_sym_7881 r) (of_ring_hom_lem_166 r.aux_sym_3807.2.2.2 (of_ideal_lem_114 r.aux_sym_3807.2.2.1)) b w (aux_lem_31527 (aux_lem_28887 u) aux_sym_5336)
    (aux_sym_828 q (aux_sym_7539 h (det_lem_27 u)))
  exact ⟨_, _, Y, ⟨φ₀, l₀, F⟩, aux_lem_3969 t, by rw [d, mul_nonsing_inv_cancel_left _ _ (det_lem_27 u)]⟩
end AuxNs6684

set_option maxHeartbeats 1000000 in
theorem aux_sym_8472 (J : aux_sym_9184 AuxNs6684) (aux_sym_847 : auxDef_996) (aux_sym_9021 : idealCoprimeDef) : auxDef_5913 := (J.aux_decl_400 (aux_sym_9184.aux_decl_400 aux_sym_847 aux_sym_9021)).mono fun {_ _ p _} e ⟨J, aux_sym_847, aux_sym_9021⟩ r ok N => by
  rintro ⟨b, h, h', G, G', Γ, aux_sym_10762⟩ P Q P' Q' h₂ _ h_step_45381 ⟨⟨k₁, m₁, -, mk⟩, -, s⟩ aux_sym_10535 aux_sym_8639 aux_sym_6313 v' ⟨c', mc', e'⟩ aux_sym_8277
  obtain ⟨G₀, G₀', γ, w, w', t, pr, ar, n, n'⟩ := id aux_sym_10762
  obtain ⟨U₀, v⟩ := J.aux_exists_lem_111 aux_sym_6313
  obtain ⟨c, rfl, ac⟩ : ∃ c : aux_sym_5046 _ e.W, h₂ = h * c.map e.W.subtype ∧ auxDef_3608 e.H ⊤ c := by
    obtain ⟨k₂, m₂, -, mk'⟩ := aux_sym_6313
    obtain ⟨k₃, m₃, q⟩ := (((aux_sym_847.2 P _ b mk).2.2.2.2.1 P' _ b mk').1 aux_sym_10535).2
    obtain ⟨c, q', ac⟩ := (J.aux_sym_3884 (mul_mem (mul_mem m₁ m₃) (J.aux_sym_3884 m₂).1)).2
    exact ⟨c, by rw [q', ← mul_assoc, ← mul_assoc, ← q, mul_assoc, (J.aux_sym_8570 (aux_sym_7642 m₂)).1, mul_one], ac⟩
  obtain ⟨c', rfl, ac'⟩ := (J.aux_sym_3884 mc').2
  subst e'
  have c1 := J.aux_lem_10273 w.1 w.2.2 v.2.2
  have c2 := J.aux_lem_10273 w'.1 w'.2.2 v'.2.2
  have E := J.aux_sym_1573 J.aux_sym_5994
  obtain ⟨d, ad, hd⟩ := E.aux_sym_10918 J.aux_sym_5994.1 (aux_sym_211 J.aux_sym_5994) ac (E.low J.aux_sym_5994 J.aux_sym_3329 (of_ideal_lem_114 (J.ideal_eq_lem_64 ▸ IsLocalRing.maximalIdeal.isMaximal _)) v.2.1 w.2.1 c1)
  obtain ⟨S, S', a₂, q, q'⟩ := conj (RingHom.ext r.aux_sym_9569.1.2.2.2) ac ac' ad hd c1 c2 ar
  have p₀ : Pair p e.H e.μ ⊤ e.ringHomDef_149 N U₀ h_step_45381 (c'⁻¹ * γ * c) := ⟨⟨v.2.1, v'.2.1⟩, aux_lem_6271 (aux_lem_28887 ac') pr.up ac,
    aux_sym_828 c1 (aux_sym_828 pr.aux_sym_1126 (aux_sym_7539 c2 (det_lem_27 ac')))⟩
  have p₁ := J.aux_sym_8474 _ N _ _ _ pr 1 _ _ _ _ r.aux_sym_9569.1 ar
  have p₂ := J.aux_sym_8474 _ N _ _ _ p₀ 1 _ _ _ _ r.aux_sym_9569.1 a₂
  have aux_sym_8300 : ∀ G, ¬ (p : aux_sym_4890 1 e.W) ∣ aux_decl_814 e.H e.μ G → IsUnit (aux_decl_814 e.H e.μ (G.map r.ι)) := fun G n => by rw [aux_lem_17408]; exact aux_sym_7042 n
  have nz : ∀ S G c, aux_sym_1456 p e.H e.μ ⊤ S → aux_sym_1456 p e.H e.μ ⊤ G → AuxNs4985 r.φ₁ S G c → auxDef_3608 e.H ⊤ c → ¬ (p : aux_sym_4890 1 e.W) ∣ aux_decl_814 e.H e.μ G →
      ¬ (p : aux_sym_4890 1 e.W) ∣ aux_decl_814 e.H e.μ S := fun S G c a b q u n d => aux_sym_7689.aux_sym_344 r ((J.aux_sym_1573 r.aux_sym_3807.1).aux_sym_10975 r.aux_sym_3807.1 r.aux_sym_3807.2.1 (of_ideal_lem_114 r.aux_sym_3807.2.2.1)
    (of_ring_hom_lem_53 a _) (of_ring_hom_lem_53 b _) (aux_decl_902 q r.ι r.aux_sym_9569.2.1) (det_lem_27 (of_ring_hom_lem_48 u _)) (aux_sym_8300 G n)) (by rw [aux_lem_17408]; simpa using map_dvd r.ι d)
  refine ⟨⟨b, _, _, S, S', _, U₀, h_step_45381, _, v, v', by
    rw [mul_assoc, ← Matrix.map_mul, mul_assoc c'⁻¹, mul_nonsing_inv_cancel_left _ _ (det_lem_27 ac'), Matrix.map_mul, ← mul_assoc, t,
      smul_mul_assoc], p₀, a₂, nz _ _ _ p₂.wn.1 p₁.wn.1 q (of_ring_hom_lem_48 ac _) n, nz _ _ _ p₂.wn.2 p₁.wn.2 q' (of_ring_hom_lem_48 ac' _) n'⟩,
    rfl, rfl, rfl, aux_sym_6313, aux_sym_8277, fun M aux_sym_3979 => ?_⟩
  obtain ⟨P₁, Q₁, a, a', _, _, e1, e2, ha, ha', m, m', f, k, f', k', rfl, rfl, ⟨F, O⟩, ⟨F', O'⟩, aux_sym_3262⟩ := s M aux_sym_3979
  dsimp only at F O F' O' aux_sym_3262
  have ne : ∀ P P' P₁ : aux_sym_3628 e, aux_sym_7106 P P' → Eq P P₁ → aux_sym_7106 P₁ P' := fun P P' P₁ n q => (aux_sym_847.1 _ _ ((aux_sym_847.1 _ _ (aux_sym_847.1 _ _ n).1).2.1 _ (.inr q))).1
  have aux_sym_5446 := of_ring_hom_lem_48 (of_ring_hom_lem_48 ac' C) (r.φ₁ ^ N)
  obtain ⟨f₂, k₂, Y, F₂, y, rfl⟩ := J.aux_lem_9394 ha r F p₂.wn.1 (of_ring_hom_lem_48 ac C) q
  obtain ⟨f₂', k₂', Y', F₂', y', rfl⟩ := J.aux_lem_9394 ha' r F' (of_ring_hom_lem_53 p₂.wn.2 (r.φ₁ ^ N)) aux_sym_5446
    (aux_decl_902 q' _ ((pow_succ' r.φ₁ N).symm.trans (pow_succ r.φ₁ N)))
  obtain ⟨P₂, g1, g2, aux_sym_8244, aux_sym_10718⟩ := aux_sym_9021 M aux_sym_3979 a ha P₁ P' b _ h _ _ _ _ _ m O (ne _ _ _ aux_sym_10535 e1) aux_sym_6313 (of_ideal_ring_hom_lem_7 y constantCoeff (aux_sym_5684 _))
    (of_ring_hom_lem_48 (aux_iff_lem_1770.1 F₂).1 _) (aux_decl_667 (aux_iff_lem_1770.1 F₂).2.1 _) (by simp only [Matrix.map_mul, mul_assoc]; rfl)
  obtain ⟨Q₂, aux_sym_5354, h_step_54695, h_step_36756, h_step_36982⟩ := aux_sym_9021 M aux_sym_3979 a' ha' Q₁ Q' b _ _ _ _ _ _ _ m' O' (ne _ _ _ aux_sym_8639 e2) aux_sym_8277 (of_ideal_ring_hom_lem_7 y' constantCoeff (aux_sym_5684 _))
    (of_ring_hom_lem_48 (aux_iff_lem_1770.1 F₂').1 _) (aux_decl_667 (aux_iff_lem_1770.1 F₂').2.1 _) (by
      simp only [Matrix.map_mul, mul_assoc, ring_hom_eq_lem_80, ring_hom_eq_lem_73 (aux_eq_lem_13834 r)]; rfl)
  refine ⟨P₂, Q₂, a, a', _, _, g1, aux_sym_5354, ha, ha', g2, h_step_54695, f₂, k₂, f₂', k₂', rfl, rfl, ⟨F₂, aux_sym_10718⟩, ⟨F₂', h_step_36982⟩, ?_⟩
  show ringHomDef_179 a a' r N (Q₂.a * P₂.a⁻¹) f₂ f₂' (k₂'⁻¹ * aux_sym_7757 r.φ₁ S ((c'.map C)⁻¹ * Γ * c.map C) N * k₂)
  clear * - J ok F F' y y' aux_sym_3262 ha ha' p₁ q aux_sym_8300 nz n n' m m' g2 aux_sym_8244 h_step_36756 ac' aux_sym_3979
  obtain ⟨aux_sym_5336, aux_sym_5555, G₁, ⟨φ₀, l₀, b₁⟩, q₁⟩ := aux_iff_lem_1770.1 F
  have w₁ := J.aux_lem_24327 ha J.pS (J.aux_sym_7881 r) ⟨φ₀, l₀, b₁⟩
  have aux_sym_10625 := (J.aux_lem_20795 ha (J.aux_decl_266 J.pS) (y φ₀).1 y).1
  have h_step_50779 := (J.aux_lem_20795 ha' (J.aux_decl_266 J.pS) (y' (.id _)).1 y').1
  have pp : Pair p e.H e.μ ⊤ r.φ₁ N G₁ G' (Γ * _) := ⟨⟨w₁, p₁.wn.2⟩, aux_lem_9223 p₁.up (aux_lem_9638 aux_sym_5336), aux_sym_828 q₁ p₁.aux_sym_1126⟩
  have F₃ := of_ring_hom_lem_209 F' r.ι r.aux_sym_9569.2.1
  rw [ring_hom_eq_lem_73 r.aux_sym_9569.2.1] at F₃
  obtain ⟨z, Z, aux_sym_3795, s⟩ := J.of_ideal_lem_46 ha' r.aux_sym_3807.1 (J.aux_lem_25517 ha ha' ok (aux_sym_3979.pow_left 2) (K.aux_lem_15787 m' (K.aux_lem_17792 J.aux_lem_226 m)) (aux_sym_3807 r)
    (aux_lem_410 pp r.aux_sym_9569.2.1) (aux_sym_8300 _ (nz _ _ _ w₁ p₁.wn.1 q₁ aux_sym_5336 n)) (aux_sym_8300 _ n')
    ⟨φ₀, l₀, aux_lem_18129 b₁ r.ι r.aux_sym_9569.2.1⟩ F₃ (of_ideal_ring_hom_lem_7 y r.ι (aux_sym_5684 _)) (by
      rw [← aux_eq_lem_14773 r.aux_sym_9569.2.1, aux_eq_lem_14343 q₁, ← aux_lem_25977 (det_lem_27 (aux_iff_lem_1770.1 F').1), ← Matrix.map_mul, ← mul_assoc]; exact aux_sym_3262)) (of_ideal_ring_hom_lem_7 y' r.ι (aux_sym_5684 _))
  refine ⟨z, Z, aux_sym_3795, aux_lem_19565 (κ := Q₁.a * P₁.a⁻¹) (aux_sym_2605.2 fun q => (aux_sym_2605.1 h_step_36756 q).aux_sym_828 ?_ (norm_nonneg _) (K.aux_lem_12701 m') (K.aux_lem_12701 (K.aux_lem_17792 J.aux_lem_226 g2))) ?_⟩
  · have := ((K.aux_lem_12701 (K.aux_lem_17792 J.aux_lem_226 m)).mul (aux_sym_2605.1 aux_sym_8244 q).symm zero_le_one (norm_nonneg _)).mul (K.aux_lem_12701 (K.aux_lem_17792 J.aux_lem_226 g2))
      (by positivity) zero_le_one
    rwa [one_mul, mul_one, mul_sub, sub_mul, mul_assoc, K.aux_eq_lem_4967 J.aux_lem_226 g2.1, K.aux_eq_lem_16587 J.aux_lem_226 m.1, mul_one, one_mul] at this
  rw [← aux_eq_lem_14773 r.aux_sym_9569.2.1, aux_eq_lem_14343 q₁, ← aux_lem_25977 (det_lem_27 (aux_iff_lem_1770.1 F').1), ← aux_lem_25977 (det_lem_27 aux_sym_10625), ← Matrix.map_mul, ← Matrix.map_mul,
    ← Matrix.map_mul] at s
  convert s using 3
  rw [aux_eq_lem_14343 q]
  simp only [aux_sym_7757, Matrix.map_mul, aux_lem_25977 (det_lem_27 (of_ring_hom_lem_48 ac' C)), Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv _ (det_lem_27 aux_sym_10625), mul_one,
    mul_nonsing_inv_cancel_left _ _ (det_lem_27 h_step_50779)]

end aux_sym_6671.aux_sym_4504.aux_sym_6424
