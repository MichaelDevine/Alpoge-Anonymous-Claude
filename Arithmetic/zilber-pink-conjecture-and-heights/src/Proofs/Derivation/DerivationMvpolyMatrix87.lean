import Proofs.MvPolynomial.MvpolyMatrixDetEq67
import Proofs.MvPolynomial.MvpolyMatrixDetEq64
import Proofs.Derivation.DerivationMatrixSubmoduleEq6
import Proofs.MvPolynomial.MvpolySubmoduleIdeal32
import Proofs.MvPolynomial.MvpolyPolyIdealEq23
import Proofs.Polynomial.PolyIdealLocalRingEqZero

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_4729.C.aux_sym_9112
open Matrix MvPolynomial aux_sym_6671 aux_sym_6671.aux_sym_7961 aux_sym_6671.aux_sym_7961.P aux_sym_6671.L
open AuxNs6498 (AuxNs38)
open Ideal.Quotient (mk mk_surjective)
variable {s : AuxNs38} {B B₁ U U' : Type} [CommRing B] [CommRing B₁] [CommRing U] [CommRing U'] (P : aux_sym_6279 B s.N s.m) (m : ℕ)
  (J : Fin s.N → Fin s.N × Fin s.N)

def AuxNs3532 (g : aux_sym_5046 s.N U) : aux_sym_5046 s.N U :=
  of fun b c => if s.w b = 1 then ∑ k, (s.L.c c (J b).1 k : U) * g k (J b).2 else if b = c then 1 else 0
def detDef_11 (g : aux_sym_5046 s.N U) : U := m * (2 * (aux_sym_9261 s.L U).det) * (g.det * (AuxNs3532 J g).det)
abbrev aux_sym_3093 (s : AuxNs38) := Option (Fin s.N × Fin s.N)
abbrev aux_sym_6119 (s : AuxNs38) := Option (Fin s.N ⊕ Option (Fin s.N) × Fin s.N × Fin s.N)
def aux_sym_7426 (y : aux_sym_3093 s → U) : aux_sym_5046 s.N U := of fun i j => y (some (i, j))
def aux_sym_2835 (φ : B →+* U) (n : Fin s.N → U) (y : aux_sym_3093 s → U) : aux_sym_6119 s → U
  | none => y none * detDef_11 m J (aux_sym_7426 y) - 1
  | some (.inl b) => if s.w b = 1 then y (some (J b)) - n b else 0
  | some (.inr (none, p)) => (aux_sym_7426 y * P.ad φ (φ ∘ P.h) - aux_sym_5325 s U * aux_sym_7426 y) p.1 p.2
  | some (.inr (some i, p)) => (aux_sym_7426 y * (P.c i).map φ - ad s.L U (fun a => aux_sym_7426 y a i) * aux_sym_7426 y) p.1 p.2
def aux_sym_4990 (φ : B →+* U) (n : Fin s.N → U) (g : aux_sym_5046 s.N U) : Prop :=
  aux_sym_5294 P φ g ∧ (∀ b, s.w b = 1 → g (J b).1 (J b).2 = n b) ∧ IsUnit (detDef_11 m J g)
theorem sum_eq_lem_541 (g : aux_sym_5046 s.N U) (a : aux_sym_3583 s.N U) (i j) : (ad s.L U a * g) i j = ∑ c, (∑ k, (s.L.c c i k : U) * g k j) * a c := by
  rw [ad, Matrix.sum_mul, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun c _ => by rw [smul_mul_assoc, mul_comm]; rfl
theorem aux_eq_lem_4500 (g : aux_sym_5046 s.N U) (a : aux_sym_3583 s.N U) (b) :
    (AuxNs3532 J g *ᵥ a) b = if s.w b = 1 then (ad s.L U a * g) (J b).1 (J b).2 else a b := by
  split_ifs with h <;> simp [AuxNs3532, h, mulVec, dotProduct, sum_eq_lem_541]
theorem aux_decl_539 (L : MatrixSumStruct s.N) (ψ : U →+* U') : ψ (aux_sym_9261 L U).det = (aux_sym_9261 L U').det := (ψ.map_det _).trans (congrArg det (by ext; simp [aux_sym_9261]))
theorem eq_of_ring_hom_lem_407 (ψ : U →+* U') (g : aux_sym_5046 s.N U) : ψ (detDef_11 m J g) = detDef_11 m J (g.map ψ) := by
  have a : ψ.mapMatrix (aux_sym_9261 s.L U) = aux_sym_9261 s.L U' := by ext; simp [aux_sym_9261]
  have b : ψ.mapMatrix (AuxNs3532 J g) = AuxNs3532 J (g.map ψ) := by ext; simp [AuxNs3532, apply_ite ψ]
  simp only [detDef_11, map_mul, map_natCast, map_ofNat, RingHom.map_det, a, b]
  rfl
variable {P m J} {φ : B →+* U} {n : Fin s.N → U} {y y' : aux_sym_3093 s → U} {g g' : aux_sym_5046 s.N U}
theorem of_ring_hom_lem_135 (ψ : U →+* U') (i) : ψ (aux_sym_2835 P m J φ n y i) = aux_sym_2835 P m J (ψ.comp φ) (ψ ∘ n) (ψ ∘ y) i := by
  rcases i with _ | b | ⟨_ | i, p⟩
  · simp only [aux_sym_2835, map_sub, map_mul, map_one, eq_of_ring_hom_lem_407]; rfl
  · simp [aux_sym_2835, apply_ite ψ]
  · refine congrFun₂ (show (_ - _ : aux_sym_5046 s.N U).map ψ = _ - _ by
      rw [Matrix.map_sub _ (map_sub ψ), Matrix.map_mul, Matrix.map_mul, eq_of_ring_hom_lem_225, eq_of_ring_hom_lem_248]; rfl) p.1 p.2
  · refine congrFun₂ (show (_ - _ : aux_sym_5046 s.N U).map ψ = _ - _ by
      rw [Matrix.map_sub _ (map_sub ψ), Matrix.map_mul, Matrix.map_mul, aux_eq_lem_10227]; rfl) p.1 p.2
theorem eq_zero_of_ring_hom_lem_4 (h : aux_sym_2835 P m J φ n y = 0) (ψ : U →+* U') : aux_sym_2835 P m J (ψ.comp φ) (ψ ∘ n) (ψ ∘ y) = 0 :=
  funext fun i => (of_ring_hom_lem_135 ψ i).symm.trans ((congrArg ψ (congrFun h i)).trans (map_zero ψ))
theorem det_lem_29 (h : IsUnit (detDef_11 m J g)) : IsUnit (m : U) ∧ aux_sym_3254 s U ∧ IsUnit g.det ∧ IsUnit (AuxNs3532 J g).det := by
  simpa only [detDef_11, aux_sym_3254, IsUnit.mul_iff, and_assoc] using h
theorem aux_sym_178 (h : aux_sym_2835 P m J φ n y = 0) : aux_sym_4990 P m J φ n (aux_sym_7426 y) :=
  have u : IsUnit (detDef_11 m J (aux_sym_7426 y)) := .of_mul_eq_one_right _ (sub_eq_zero.1 (congrFun h none))
  ⟨of_ring_hom_lem_202 ((isUnit_iff_isUnit_det _).2 (det_lem_29 u).2.2.1)
    (fun i => sub_eq_zero.1 (Matrix.ext fun a b => congrFun h (some (.inr (some i, a, b)))))
    (sub_eq_zero.1 (Matrix.ext fun a b => congrFun h (some (.inr (none, a, b))))),
    fun b e => sub_eq_zero.1 ((if_pos e).symm.trans (congrFun h (some (.inl b)))), u⟩
theorem aux_sym_4990.ex (h : aux_sym_4990 P m J φ n g) : ∃ y, aux_sym_7426 y = g ∧ aux_sym_2835 P m J φ n y = 0 := by
  obtain ⟨u, e⟩ := h.2.2.exists_left_inv
  refine ⟨(·.elim u fun p => g p.1 p.2), rfl, funext fun i => ?_⟩
  rcases i with _ | b | ⟨_ | i, p⟩
  · exact sub_eq_zero.2 e
  · exact ite_eq_right_iff.2 fun o => sub_eq_zero.2 (h.2.1 b o)
  · exact congrFun₂ (sub_eq_zero.2 h.1.2.2) p.1 p.2
  · exact congrFun₂ (sub_eq_zero.2 (eq_of_ring_hom_lem_37 h.1 i)) p.1 p.2
theorem aux_eq_lem_15030 (h : aux_sym_2835 P m J φ n y = 0) (h' : aux_sym_2835 P m J φ n y' = 0) (e : aux_sym_7426 y = aux_sym_7426 y') : y = y' := funext fun j => by
  rcases j with _ | p
  · exact (aux_sym_178 h').2.2.mul_right_cancel ((e ▸ sub_eq_zero.1 (congrFun h none)).trans (sub_eq_zero.1 (congrFun h' none)).symm)
  · exact congrFun₂ e p.1 p.2
theorem aux_eq_lem_11021 {b : Fin s.N} (h : s.w b ≠ 1) : (((s.w b : ℕ) : U) - 1) * (((s.w b : ℕ) : U) - 1) = 1 := by
  generalize s.w b = k at h
  fin_cases k
  · simp
  · exact absurd rfl h
  · norm_num
section
variable {I : Ideal U} (hI : I * I = ⊥)
local notation "q" => RingHom.mapMatrix (mk I)
theorem aux_mem_lem_2363 {M : aux_sym_5046 s.N U} {x : aux_sym_3583 s.N U} {i} (h : ∀ j, M i j * x j ∈ I) : (M *ᵥ x) i ∈ I :=
  show ∑ j, M i j * x j ∈ I from I.sum_mem fun j _ => h j
theorem aux_lem_9626 {a : aux_sym_3583 s.N U} (h : ∀ i, a i ∈ I) : q (ad s.L U a) = 0 := (aux_eq_lem_10227 _ a).trans (by
  rw [show mk I ∘ a = 0 from funext fun i => Ideal.Quotient.eq_zero_iff_mem.2 (h i)]; exact (aux_sym_5248 _ _).map_zero)
include hI
theorem aux_lem_361 (h : aux_sym_4990 P m J φ n g) (h' : aux_sym_4990 P m J φ n g') (e : q g = q g') : g = g' := by
  obtain ⟨-, ⟨-, k⟩, u, v⟩ := det_lem_29 h'.2.2
  obtain ⟨-, a1, a2⟩ := eq_of_ring_hom_lem_95 h.1 h'.1
  have a3 := nonsing_inv_mul_cancel_right g' g u
  have aux_sym_6438 : q (g * g'⁻¹) = 1 := by rw [map_mul, e, ← map_mul, mul_nonsing_inv _ u, map_one]
  obtain ⟨D, hD⟩ : ∃ D, g * g'⁻¹ = 1 + D := ⟨_, (add_sub_cancel _ _).symm⟩
  rw [hD] at a1 a2 a3 aux_sym_6438
  rw [map_add, map_one, add_eq_left] at aux_sym_6438
  obtain ⟨a, rfl⟩ := aux_decl_300 k (δ := D) fun x => by
    have := a1 x
    rw [add_mulVec, one_mulVec, aux_sym_5935, add_mul, add_mul, mul_add, mul_add, aux_sym_154 hI (aux_lem_9626 (a := D *ᵥ x) fun i => aux_mem_lem_2363 fun j =>
      I.mul_mem_right _ (aux_decl_244.1 aux_sym_6438 i j)) aux_sym_6438] at this
    linear_combination (norm := noncomm_ring) -this
  have aux_sym_6135 : aux_sym_5325 s U *ᵥ a = 0 := aux_lem_2096 k ((aux_eq_lem_10016 s a).trans (Eq.trans (by linear_combination (norm := noncomm_ring) -a2)
    (aux_sym_5248 _ _).map_zero.symm))
  have : a = 0 := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 v) (funext fun b => by
    rw [mulVec_zero, aux_eq_lem_4500]
    split_ifs with o
    · have := congrFun₂ a3 (J b).1 (J b).2
      rwa [add_mul, one_mul, Matrix.add_apply, h.2.1 b o, h'.2.1 b o, add_eq_left] at this
    · rw [← one_mul (a b), ← aux_eq_lem_11021 o, mul_assoc, show _ * a b = 0 from (mulVec_diagonal _ _ _).symm.trans (congrFun aux_sym_6135 b), mul_zero]
      rfl)
  rw [← a3, this, aux_eq_lem_15803, map_zero, add_zero, one_mul]
theorem aux_sym_7063 (ok : P.AuxNs149) {G : aux_sym_5046 s.N (U ⧸ I)} (h : aux_sym_4990 P m J ((mk I).comp φ) (mk I ∘ n) G) : ∃ g, aux_sym_4990 P m J φ n g ∧ q g = G := by
  have un {g : aux_sym_5046 s.N U} (e : q g = G) : IsUnit (detDef_11 m J g) := of_ideal_lem_47 I ((sq I).trans hI) _ (by
    rw [eq_of_ring_hom_lem_407]; exact (show g.map (mk I) = G from e) ▸ h.2.2)
  choose g₀ e using fun i j => mk_surjective (G i j)
  obtain rfl : (of g₀).map (mk I) = G := Matrix.ext e
  obtain ⟨g, gi, c⟩ := aux_lem_4397 s B U P φ ok (det_lem_29 (un (g := of g₀) rfl)).2.1 I _ hI h.1
  have c := sub_eq_zero.1 ((map_sub q _ _).symm.trans (aux_decl_244.2 c))
  obtain ⟨a, ha, hb⟩ : ∃ a, (∀ i, a i ∈ I) ∧ AuxNs3532 J g *ᵥ a = fun b => if s.w b = 1 then n b - g (J b).1 (J b).2 else 0 :=
    ⟨(AuxNs3532 J g)⁻¹ *ᵥ fun b => if s.w b = 1 then n b - g (J b).1 (J b).2 else 0, fun i => aux_mem_lem_2363 fun b => I.mul_mem_left _ (by
      split_ifs with o
      exacts [Ideal.Quotient.eq.1 ((h.2.1 b o).symm.trans (congrFun₂ c _ _).symm), zero_mem _]),
      by rw [mulVec_mulVec, mul_nonsing_inv _ (det_lem_29 (un c)).2.2.2, one_mulVec]⟩
  have hb b := (aux_eq_lem_4500 J g a b).symm.trans (congrFun hb b)
  have d := aux_lem_9626 ha
  have o : q (1 + ad s.L U a) = 1 := by rw [map_add, d, add_zero, map_one]
  have c' : q ((1 + ad s.L U a) * g) = (of g₀).map (mk I) := by rw [map_mul, o, one_mul]; exact c
  refine ⟨_, ⟨of_ring_hom_lem_169 gi ⟨aux_sym_10394 hI (o ▸ isUnit_one), fun x => ?_, ?_⟩, fun b e => ?_, un c'⟩, c'⟩
  · have e1 := aux_sym_154 hI (show q (ad s.L U a * ad s.L U x - ad s.L U x * ad s.L U a) = 0 by simp only [map_sub, map_mul, d]; simp) d
    rw [add_mulVec, one_mulVec, aux_sym_5935, aux_eq_lem_5927]
    linear_combination (norm := noncomm_ring) -e1
  · have e1 := aux_eq_lem_10016 s a
    rw [show aux_sym_5325 s U *ᵥ a = 0 from funext fun b => (mulVec_diagonal _ _ _).trans (by
      by_cases e : s.w b = 1
      · simp [e]
      · simp [show a b = 0 by simpa only [if_neg e] using hb b]), aux_eq_lem_15803, map_zero] at e1
    linear_combination (norm := noncomm_ring) e1
  · have := hb b
    rw [if_pos e, if_pos e] at this
    rw [add_mul, one_mul, Matrix.add_apply, this, add_sub_cancel]
end
section
variable (P m J) (φ : B →+* B₁) (n : Fin s.N → B₁)
abbrev aux_sym_1409 := MvPolynomial (aux_sym_3093 s) B₁ ⧸ Ideal.span (Set.range (aux_sym_2835 P m J ((C : B₁ →+* MvPolynomial (aux_sym_3093 s) B₁).comp φ) (C ∘ n) X))
def aux_sym_6838 (j : aux_sym_3093 s) : aux_sym_1409 P m J φ n := mk _ (X j)
def aux_sym_6936 : B₁ →+* aux_sym_1409 P m J φ n := algebraMap _ _
theorem aux_eq_zero_lem_1429 : aux_sym_2835 P m J ((aux_sym_6936 P m J φ n).comp φ) (aux_sym_6936 P m J φ n ∘ n) (aux_sym_6838 P m J φ n) = 0 := funext fun i =>
  (of_ring_hom_lem_135 (φ := C.comp φ) (n := C ∘ n) (y := X) (mk _) i).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩))
variable {P m J φ n}
theorem aux_decl (c : B₁ →+* U) (h : aux_sym_2835 P m J (c.comp φ) (c ∘ n) y = 0) :
    ∃ θ : aux_sym_1409 P m J φ n →+* U, θ.comp (aux_sym_6936 P m J φ n) = c ∧ θ ∘ aux_sym_6838 P m J φ n = y := by
  have a : (eval₂Hom c y).comp C = c := RingHom.ext (eval₂Hom_C c y)
  have b : eval₂Hom c y ∘ X = y := funext (eval₂Hom_X' c y)
  exact ⟨Ideal.Quotient.lift _ (eval₂Hom c y) (Ideal.span_le (I := RingHom.ker _) |>.2 (Set.range_subset_iff.2 fun i =>
    (of_ring_hom_lem_135 _ i).trans (by rw [← RingHom.comp_assoc, ← Function.comp_assoc, ← RingHom.coe_comp, a, b, h]; rfl))), a, b⟩
theorem eq_of_ring_hom_lem_68 {θ θ' : aux_sym_1409 P m J φ n →+* U} (a : θ.comp (aux_sym_6936 P m J φ n) = θ'.comp (aux_sym_6936 P m J φ n))
    (b : θ ∘ aux_sym_6838 P m J φ n = θ' ∘ aux_sym_6838 P m J φ n) : θ = θ' :=
  Ideal.Quotient.ringHom_ext (ringHom_ext (RingHom.congr_fun a) (congrFun b))
theorem eq_zero_of_ring_hom_lem_13 (θ : aux_sym_1409 P m J φ n →+* U) {c : B₁ →+* U} (e : θ.comp (aux_sym_6936 P m J φ n) = c) :
    aux_sym_2835 P m J (c.comp φ) (c ∘ n) (θ ∘ aux_sym_6838 P m J φ n) = 0 := e ▸ eq_zero_of_ring_hom_lem_4 (aux_eq_zero_lem_1429 P m J φ n) θ
variable (m J φ n) in
theorem aux_lem_316 (ok : P.AuxNs149) : (aux_sym_6936 P m J φ n).Etale := RingHom.etale_algebraMap.2 ⟨Algebra.FormallyEtale.iff_comp_bijective.2
    fun U _ _ I hI => ⟨fun θ θ' e => ?_, fun θ => ?_⟩, .quotient (Submodule.fg_span (Set.finite_range _))⟩
where finally
  · have a := eq_zero_of_ring_hom_lem_13 θ.toRingHom θ.comp_algebraMap
    have b := eq_zero_of_ring_hom_lem_13 θ'.toRingHom θ'.comp_algebraMap
    exact AlgHom.coe_ringHom_injective (eq_of_ring_hom_lem_68 (θ.comp_algebraMap.trans θ'.comp_algebraMap.symm)
      (aux_eq_lem_15030 a b (aux_lem_361 ((sq I).symm.trans hI) (aux_sym_178 a) (aux_sym_178 b) (Matrix.ext fun i j => AlgHom.congr_fun e _))))
  · have a := eq_zero_of_ring_hom_lem_13 θ.toRingHom (c := (mk I).comp (algebraMap B₁ U)) θ.comp_algebraMap
    obtain ⟨g, h', e⟩ := aux_sym_7063 (φ := (algebraMap B₁ U).comp φ) (n := algebraMap B₁ U ∘ n) ((sq I).symm.trans hI) ok (aux_sym_178 a)
    obtain ⟨y, rfl, h⟩ := h'.ex
    obtain ⟨η, c, rfl⟩ := aux_decl _ h
    exact ⟨⟨η, RingHom.congr_fun c⟩, AlgHom.coe_ringHom_injective (eq_of_ring_hom_lem_68 ((AlgHom.comp_algebraMap _).trans θ.comp_algebraMap.symm)
      (aux_eq_lem_15030 (eq_zero_of_ring_hom_lem_4 h (mk I)) a e))⟩
end
theorem det_ne_zero_lem_3 {K : Type} [Field K] {g : aux_sym_5046 s.N K} (u : IsUnit g) (k : IsUnit (aux_sym_9261 s.L K).det) : ∃ J, (AuxNs3532 J g).det ≠ 0 := by
  let v (p : Fin s.N × Fin s.N) (c : {b // s.w b = 1}) : K := ∑ k, (s.L.c c p.1 k : K) * g k p.2
  have e (a : aux_sym_3583 s.N K) (h : ∀ b, s.w b ≠ 1 → a b = 0) (p) : v p ⬝ᵥ (fun c => a c) = (ad s.L K a * g) p.1 p.2 := by
    rw [sum_eq_lem_541, ← Fintype.sum_subtype_add_sum_subtype (s.w · = 1), Finset.sum_eq_zero fun (c : {b // ¬s.w b = 1}) _ => by
      rw [h _ c.2, mul_zero], add_zero]
    rfl
  have top : Submodule.span K (Set.range v) = ⊤ := by_contra fun o => by
    obtain ⟨f, aux_sym_1305, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 o)
    let a (b : Fin s.N) : K := if h : s.w b = 1 then f fun j => if ⟨b, h⟩ = j then 1 else 0 else 0
    have r (z) : f z = z ⬝ᵥ fun c => a c := (f.pi_apply_eq_sum_univ z).trans (Finset.sum_congr rfl fun c _ => by simp [a, c.2])
    have : a = 0 := aux_lem_2096 k (u.mul_right_cancel (Matrix.ext fun i j => by
      rw [← e a (fun b o => dif_neg o) (i, j), ← r, hf (Submodule.subset_span ⟨_, rfl⟩), aux_eq_lem_15803, map_zero, zero_mul]; rfl))
    exact aux_sym_1305 (LinearMap.ext fun z => (r z).trans (by simp [this]))
  obtain ⟨f, f1, -, f2⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  let ε := Fintype.equivFinOfCardEq (α := {b // s.w b = 1}) (n := Module.finrank K (Submodule.span K (Set.range v))) (by rw [top]; simp)
  choose j hj using f1
  refine ⟨fun b => if h : s.w b = 1 then j (ε ⟨b, h⟩) else (b, b), fun o => ?_⟩
  obtain ⟨a, a0, h⟩ := exists_mulVec_eq_zero_iff.2 o
  have h b := (aux_eq_lem_4500 _ g a b).symm.trans (congrFun h b)
  have z b (o : s.w b ≠ 1) : a b = 0 := (if_neg o).symm.trans (h b)
  have : (fun c : {b // s.w b = 1} => a c) = 0 := mulVec_injective_of_isUnit (linearIndependent_rows_iff_isUnit.1
    (show LinearIndependent K (of (f ∘ ε)).row from f2.comp ε ε.injective)) (funext fun b => by
      have := h b
      rw [if_pos b.2, dif_pos b.2, ← e a z, hj] at this
      rw [mulVec_zero]; exact this)
  exact a0 (funext fun b => if o : s.w b = 1 then congrFun this ⟨b, o⟩ else z b o)
theorem eq_of_derivation_lem_533 {d : Derivation ℤ U U} {a : aux_sym_3583 s.N U} (h : aux_sym_4990 P m J φ n g) (z : ∀ b, d (n b) = 0) (c : aux_sym_10149 P φ g d a) :
    AuxNs3532 J g *ᵥ a = fun b => if s.w b = 1 then (g * P.aux_sym_281 φ d) (J b).1 (J b).2 else
      (((s.w b : ℕ) : U) - 1) * (g *ᵥ (d ∘ φ ∘ P.h - P.aux_sym_281 φ d *ᵥ φ ∘ P.h)) b := funext fun b => by
  rw [aux_eq_lem_4500]
  split_ifs with o
  · rw [← c.2, Matrix.add_apply, map_apply, h.2.1 b o, z, zero_add]
  have e : d ∘ (g *ᵥ φ ∘ P.h) = 0 := aux_lem_2096 (det_lem_29 h.2.2).2.1.2 (by rw [← aux_eq_lem_14238, aux_eq_lem_10701 h.1, aux_eq_zero_lem_1210, aux_eq_lem_15803, map_zero])
  have e' : d ∘ (g *ᵥ φ ∘ P.h) = g.map d *ᵥ φ ∘ P.h + g *ᵥ d ∘ φ ∘ P.h :=
    funext fun i => congrFun₂ (of_matrix_lem_57 d g (of fun i (_ : Unit) => φ (P.h i))) i ()
  rw [e, eq_sub_of_add_eq c.2, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_10312, aux_eq_lem_10701 h.1] at e'
  rw [show g *ᵥ (d ∘ φ ∘ P.h - P.aux_sym_281 φ d *ᵥ φ ∘ P.h) = aux_sym_5325 s U *ᵥ a by rw [mulVec_sub]; linear_combination -e', aux_sym_5325, mulVec_diagonal,
    ← mul_assoc, aux_eq_lem_11021 o, one_mul]

variable {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {S : Finset (aux_sym_5046 s.N ℚ)}
variable (P 𝒬 S) in
structure aux_sym_10496 : Prop where
  ok : P.AuxNs149
  kl : IsUnit (aux_sym_9261 s.L ℂ).det
  ex : ∀ ε : B →+* ℂ, ∃ g, AuxNs199 P 𝒬 ε g
  out : ∀ (ε : B →+* ℂ) g, aux_sym_5294 P ε g → ∃ δ ∈ S, ∀ Q ∈ 𝒬, mvpolyRingHomDef P ε g Q = MvPolynomial.map (Rat.castHom ℂ) (aux_sym_2029 δ Q)
variable (𝒬 S) in
def aux_sym_6166 (k : Type) [Field k] : Prop := ∀ δ ∈ S, ∀ Q ∈ 𝒬, ∀ e, (((aux_sym_2029 δ Q).coeff e).num : k) = 0 → (aux_sym_2029 δ Q).coeff e = 0
theorem complex_lem_339 : aux_sym_6166 𝒬 S ℂ := fun _ _ _ _ _ h => Rat.num_eq_zero.1 (Int.cast_eq_zero.1 h)
theorem aux_iff_lem_1971 (gi : aux_sym_5294 P φ g) (ψ : U →+* U') : AuxNs199 P 𝒬 (ψ.comp φ) (g.map ψ) ↔ ∀ Q ∈ 𝒬, ∀ e, ψ ((mvpolyRingHomDef P φ g Q).coeff e) = 0 :=
  (and_iff_right (of_ring_hom_lem_45 P gi ψ)).trans (forall₂_congr fun Q _ => by
    rw [← mvpoly_iff_of_ring_hom_lem P (of_ring_hom_lem_45 P gi ψ).1, ← mvpoly_eq_of_ring_hom_lem_7 P φ g gi.1, MvPolynomial.ext_iff]
    simp only [coeff_map]
    rfl)
variable (P 𝒬 J) in
def aux_sym_9970 (ε : B →+* ℂ) (n : Fin s.N → ℂ) (y : aux_sym_3093 s → ℂ) : Prop := aux_sym_2835 P 1 J ε n y = 0 ∧ AuxNs199 P 𝒬 ε (aux_sym_7426 y)
variable (hy : aux_sym_10496 P 𝒬 S)
include hy
theorem aux_lem_27108 (gi : aux_sym_5294 P φ g) : ∃ r : U, (∀ θ : U →+* ℂ, θ r ≠ 0 → AuxNs199 P 𝒬 (θ.comp φ) (g.map θ)) ∧
    ∀ (k : Type) [Field k] (θ : U →+* k), aux_sym_6166 𝒬 S k → AuxNs199 P 𝒬 (θ.comp φ) (g.map θ) → θ r ≠ 0 := by
  classical
  choose! Q hQ e he using fun δ (h : ∃ Q ∈ 𝒬, ∃ e, (aux_sym_2029 δ Q).coeff e ≠ 0) => h
  refine ⟨∏ δ ∈ S with ∃ Q ∈ 𝒬, ∃ e, (aux_sym_2029 δ Q).coeff e ≠ 0, (((aux_sym_2029 δ (Q δ)).coeff (e δ)).den * (mvpolyRingHomDef P φ g (Q δ)).coeff (e δ) -
    ((aux_sym_2029 δ (Q δ)).coeff (e δ)).num), fun θ h => ?_, fun k _ θ z h => ?_⟩
  · obtain ⟨δ, d, o⟩ := hy.out _ _ (of_ring_hom_lem_45 P gi θ)
    have o Q (q : Q ∈ 𝒬) e : θ ((mvpolyRingHomDef P φ g Q).coeff e) = ((aux_sym_2029 δ Q).coeff e : ℚ) := by
      rw [← coeff_map, mvpoly_eq_of_ring_hom_lem_7 P φ g gi.1, o Q q, coeff_map]; rfl
    refine (aux_iff_lem_1971 gi θ).2 fun Q' q e' => by_contra fun u => h ?_
    have b : ∃ Q ∈ 𝒬, ∃ e, (aux_sym_2029 δ Q).coeff e ≠ 0 := ⟨Q', q, e', fun v => u (by rw [o Q' q, v, Rat.cast_zero])⟩
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨d, b⟩) ?_
    rw [map_sub, map_mul, o _ (hQ δ b), map_natCast, map_intCast, sub_eq_zero]
    exact_mod_cast Rat.den_mul_eq_num _
  · rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun δ d => ?_
    obtain ⟨d, b⟩ := Finset.mem_filter.1 d
    rw [map_sub, map_mul, (aux_iff_lem_1971 gi θ).1 h _ (hQ δ b), mul_zero, zero_sub, neg_ne_zero, map_intCast]
    exact mt (z δ d _ (hQ δ b) _) (he δ b)
theorem aux_sym_3427 {φ : B →+* B₁} {n : Fin s.N → B₁} (c : B₁ →+* ℂ) {y} (h : aux_sym_9970 P J 𝒬 (c.comp φ) (c ∘ n) y) :
    ∃ (r : aux_sym_1409 P 1 J φ n) (b : B₁), c b ≠ 0 ∧ (∀ (θ : aux_sym_1409 P 1 J φ n →+* ℂ) x, θ.comp (aux_sym_6936 P 1 J φ n) = x → θ r ≠ 0 →
      aux_sym_9970 P J 𝒬 (x.comp φ) (x ∘ n) (θ ∘ aux_sym_6838 P 1 J φ n)) ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (x : B₁ →+* k), x b ≠ 0 →
        ∃ θ : aux_sym_1409 P 1 J φ n →+* k, θ.comp (aux_sym_6936 P 1 J φ n) = x ∧ θ r ≠ 0 := by
  obtain ⟨θ, rfl, rfl⟩ := aux_decl c h.1
  obtain ⟨r, r1, r2⟩ := aux_lem_27108 hy (aux_sym_178 (aux_eq_zero_lem_1429 P 1 J φ n)).1
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := aux_sym_2206.R.aux_sym_10587 (aux_lem_316 1 J φ n hy.ok) r _ (RingHom.ker_isPrime θ) (r2 ℂ θ complex_lem_339 h.2)
  exact ⟨r, b, aux_sym_8407, fun η x e u => ⟨eq_zero_of_ring_hom_lem_13 η e, e ▸ r1 η u⟩, aux_sym_6691⟩
theorem aux_decl_192 (ε : B →+* ℂ) : ∃ J, ∃ b : MvPolynomial (Fin s.N) ℂ, b ≠ 0 ∧ ∀ n, eval n b ≠ 0 → ∃ y, aux_sym_9970 P J 𝒬 ε n y := by
  obtain ⟨g, h⟩ := hy.ex ε
  obtain ⟨J, d⟩ := det_ne_zero_lem_3 h.1.1 hy.kl
  obtain ⟨y, rfl, e⟩ := aux_sym_4990.ex (m := 1) (J := J) ⟨h.1, fun _ _ => rfl, ((Nat.cast_ne_zero.2 one_ne_zero).isUnit.mul
    (two_ne_zero.isUnit.mul hy.kl)).mul (((isUnit_iff_isUnit_det _).1 h.1.1).mul d.isUnit)⟩
  have a (n : Fin s.N → ℂ) : (eval n).comp (C.comp ε) = ε ∧ eval n ∘ X = n := ⟨RingHom.ext fun _ => eval_C _, funext eval_X⟩
  obtain ⟨r, b, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_sym_3427 hy (φ := C.comp ε) (n := X) (eval _) (by rw [(a _).1, (a _).2]; exact ⟨e, h⟩)
  refine ⟨J, b, fun o => aux_sym_8407 (o ▸ map_zero _), fun n u => ?_⟩
  obtain ⟨θ, u, v⟩ := aux_sym_5404 ℂ _ u
  have := aux_sym_6691 θ _ u v
  rw [(a _).1, (a _).2] at this
  exact ⟨_, this⟩
variable [IsDomain B] [CharZero B] [Algebra.FiniteType ℤ B]
theorem AuxNs334 {G : Set (Fin s.N → ℕ)} (hG : ∀ ε : B →+* ℂ, ∃ J, ∃ n ∈ G, ∃ y, aux_sym_9970 P J 𝒬 ε (Nat.cast ∘ n) y) : ∃ M : ℤ, M ≠ 0 ∧
    ∀ (V : ValuationSubring ℂ) (x : B →+* V), IsUnit (M : V) → ∃ J, ∃ n ∈ G, ∃ y, (∀ j, y j ∈ V) ∧
      aux_sym_9970 P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y := by
  obtain ⟨M, M0, h⟩ : ∃ M : ℤ, M ≠ 0 ∧ (M : B) ∈ Ideal.span {b | ∀ (V : ValuationSubring ℂ) (x : B →+* V), IsUnit (x b) →
      ∃ J, ∃ n ∈ G, ∃ y, (∀ j, y j ∈ V) ∧ aux_sym_9970 P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y} := by
    by_contra! o
    obtain ⟨ε, o⟩ := ring_hom_complex_le_of_ideal_lem _ o
    obtain ⟨J, n, hn, y, h⟩ := hG ε
    have a (x : B →+* ℂ) : x ∘ Nat.cast ∘ n = Nat.cast ∘ n := funext fun _ => map_natCast _ _
    obtain ⟨r, b, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_sym_3427 hy (φ := .id B) (n := Nat.cast ∘ n) ε (a ε ▸ h)
    refine aux_sym_8407 (o (Ideal.subset_span fun V x u => ?_))
    have := aux_sym_2206.R.aux_lem_4304 (V := V)
    obtain ⟨θ, c, v⟩ := aux_sym_5404 _ ((IsLocalRing.residue V).comp x) (u.map (IsLocalRing.residue V)).ne_zero
    obtain ⟨η, ⟨rfl, rfl⟩, -⟩ := aux_sym_2206.R.ring_hom_eq_lem_44 (aux_lem_316 1 J _ _ hy.ok) V x θ c
    exact ⟨J, n, hn, _, fun j => (η _).2, a _ ▸ aux_sym_6691 (V.subtype.comp η) _ rfl fun z => v (by
      rw [RingHom.comp_apply, show η r = 0 from Subtype.ext z, map_zero])⟩
  exact ⟨M, M0, fun V x u => by_contra fun o => (Ideal.span_le (I := (IsLocalRing.maximalIdeal V).comap x)).2
    (by exact fun b q v => o (q V x v)) h (map_intCast x M ▸ u)⟩
theorem aux_lem_12688 (aux_sym_10448 : φ.Etale) (gi : aux_sym_5294 P φ g) {k : Type} [Field k] (θ : U →+* k) (z : aux_sym_6166 𝒬 S k) (h : AuxNs199 P 𝒬 (θ.comp φ) (g.map θ)) :
    ∃ r, θ r ≠ 0 ∧ ∀ (U' : Type) [CommRing U'] (ψ : U →+* U'), IsRegular (ψ r) → AuxNs199 P 𝒬 (ψ.comp φ) (g.map ψ) := by
  obtain ⟨r, r1, r2⟩ := aux_lem_27108 hy gi
  have aux_sym_10448 := (φ.etale_iff_formallyUnramified_and_smooth.1 aux_sym_10448).2
  have := Algebra.FiniteType.isNoetherianRing ℤ B
  have := of_ring_hom_lem_16 aux_lem_20407 φ aux_sym_10448
  have := of_ring_hom_lem_164 φ (RingHom.smooth_def.1 aux_sym_10448).2
  refine ⟨r, r2 k θ z h, fun U' _ ψ u => (aux_iff_lem_1971 gi ψ).2 fun Q q e => u.left.mul_left_eq_zero_iff.1 ?_⟩
  rw [← map_mul, eq_zero_of_ring_hom_complex_lem_8 (ne_zero_of_ring_hom_lem_12 φ aux_sym_10448) (r * _) fun η => ?_, map_zero]
  rw [map_mul, mul_eq_zero, or_iff_not_imp_left]
  exact fun v => (aux_iff_lem_1971 gi η).1 (r1 η v) Q q e
theorem aux_sym_5789 {p e : ℕ} (hp : p.Prime) (he : 0 < e) {k : Type} [Field k] [CharP k p] {x : B →+* k} (hx : ∀ a, x a ^ p ^ e = x a)
    {g : aux_sym_5046 s.N k} (h : AuxNs199 P 𝒬 x g) (un : aux_sym_3254 s k) (z : aux_sym_6166 𝒬 S k) (lang : ∀ g : aux_sym_5046 s.N k, Lie.AuxNs120 s.L g → Commute g (aux_sym_5325 s k) →
      (∀ Q ∈ 𝒬, aux_sym_6682 (Int.castRingHom k) g Q = map (Int.castRingHom k) Q) → ∃ u : aux_sym_5046 s.N k, Lie.AuxNs120 s.L u ∧ Commute u (aux_sym_5325 s k) ∧
        (∀ Q ∈ 𝒬, aux_sym_6682 (Int.castRingHom k) u Q = map (Int.castRingHom k) Q) ∧ u.map (· ^ p ^ e) * g = u) :
    ∃ (U : Type) (_ : CommRing U) (ι : B →+* U) (g : aux_sym_5046 s.N U) (y : U →+* k), ι.Etale ∧ AuxNs199 P 𝒬 ι g ∧ y.comp ι = x ∧
      ∀ r, y r ^ p ^ e = y r := by
  have := ExpChar.prime (R := k) hp
  have fx : (iterateFrobenius k p e).comp x = x := RingHom.ext hx
  have h' := fx ▸ of_mvpoly_ring_hom_lem_29 h (iterateFrobenius k p e)
  obtain ⟨a1, a2, a3⟩ := eq_of_ring_hom_lem_95 h'.1 h.1
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939, u4⟩ := lang _ ⟨a1, a2⟩ a3 fun Q q => by
    rw [eq_of_mvpoly_lem_124, h'.2 Q q]; exact sub_eq_zero.1 ((mvpoly_iff_of_ring_hom_lem P h.1.1).2 (h.2 Q q))
  have i : AuxNs199 P 𝒬 x (u * g) := ⟨of_ring_hom_lem_169 h.1 ⟨u1.1, u1.2, aux_sym_8753⟩, fun Q q => by rw [eq_of_mvpoly_lem_124, aux_sym_10939 Q q, ← mvpoly_eq_lem_126, h.2 Q q]⟩
  have f : (u * g).map (iterateFrobenius k p e) = u * g := by
    conv_rhs => rw [← u4, mul_assoc, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 h.1.1)]
    exact Matrix.map_mul
  obtain ⟨y, ⟨rfl, y2⟩, h_step_28263⟩ := ring_hom_eq_of_mvpoly_eval_lem P (C ((2 * (aux_sym_9261 s.L ℤ).det.natAbs : ℕ) : B) * 1) x _ i.1 (by
    have : (aux_sym_9261 s.L k).det = ((aux_sym_9261 s.L ℤ).det : k) := ((Int.castRingHom k).map_det _).symm
    rw [mul_one, eval₂Hom_C, map_natCast, Nat.cast_mul]
    refine un.1.mul (Ne.isUnit fun o => un.2.ne_zero ?_)
    rw [this, ← Int.sign_mul_natAbs (det _), Int.cast_mul, Int.cast_natCast, o, mul_zero])
  obtain ⟨U, _, ψ, η, aux_sym_8407, rfl, aux_sym_5404⟩ := aux_lem_16625 B _ k _ y p e hp he (of_det_lem_6 aux_lem_4397 P hy.ok 1 _
    (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _))) (dvd_mul_right _ _)) (RingHom.congr_fun
      (h_step_28263 ((iterateFrobenius k p e).comp y) ⟨fx, (congrArg (·.map (iterateFrobenius k p e)) y2).trans f⟩))
  obtain ⟨r, r1, r2⟩ := aux_lem_12688 hy aux_sym_8407 (of_ring_hom_lem_45 P (aux_lem_25231 P _) ψ) η z (y2 ▸ i :)
  have c := IsLocalization.Away.lift_comp (S := Localization.Away r) r r1.isUnit
  exact ⟨Localization.Away r, _, _, _, _, aux_sym_2206.R.aux_sym_10632 aux_sym_8407 (RingHom.etale_algebraMap.2 (.of_isLocalizationAway r)),
    r2 _ _ (IsLocalization.Away.algebraMap_isUnit r).isRegular, RingHom.ext fun _ => RingHom.congr_fun c _, RingHom.congr_fun
      (IsLocalization.ringHom_ext (.powers r) (j := (iterateFrobenius k p e).comp _) (by
        rw [RingHom.comp_assoc, c]; exact RingHom.ext aux_sym_5404))⟩
variable {M : ℕ} (aux_sym_3994 : aux_sym_2206.aux_sym_10607 (algebraMap B (Localization.Away (M : B)) ∘ P.t))
include aux_sym_3994
theorem comp (d : M ∣ m) {V : ValuationSubring ℂ} (x : B →+* V) (u : IsUnit (m : V)) {n : Fin s.N → ℕ} {y} (v : ∀ j, y j ∈ V)
    (h : aux_sym_9970 P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y) : ∃ (e : aux_sym_1409 P m J (.id B) (Nat.cast ∘ n)) (η : Localization.Away e →+* V),
      IsIdempotentElem e ∧ IsDomain (Localization.Away e) ∧ η.comp ((algebraMap _ _).comp (aux_sym_6936 P m J (.id B) (Nat.cast ∘ n))) = x ∧
        AuxNs199 P 𝒬 ((algebraMap _ (Localization.Away e)).comp (aux_sym_6936 P m J (.id B) (Nat.cast ∘ n)))
          (aux_sym_7426 (algebraMap _ (Localization.Away e) ∘ aux_sym_6838 P m J (.id B) (Nat.cast ∘ n : _ → B))) := by
  lift y to aux_sym_3093 s → V using v
  have a : aux_sym_4990 P 1 J x (x ∘ Nat.cast ∘ n) (aux_sym_7426 y) := aux_sym_178 (funext fun i => Subtype.ext ((of_ring_hom_lem_135 V.subtype i).trans (by
    rw [show V.subtype ∘ x ∘ Nat.cast ∘ n = Nat.cast ∘ n from funext fun _ => map_natCast (V.subtype.comp x) _]
    exact congrFun h.1 i)))
  obtain ⟨-, a1, a2, a3⟩ := det_lem_29 a.2.2
  obtain ⟨y', b, c⟩ := aux_sym_4990.ex (m := m) ⟨a.1, a.2.1, (u.mul (a1.1.mul a1.2)).mul (a2.mul a3)⟩
  obtain ⟨θ, rfl, rfl⟩ := aux_decl (φ := .id B) x c
  have aux_sym_4369 := aux_lem_316 m J (.id B) (Nat.cast ∘ n) hy.ok
  have gi := aux_sym_178 (aux_eq_zero_lem_1429 P m J (.id B) (Nat.cast ∘ n))
  have l := IsLocalization.Away.lift_comp (S := Localization.Away (M : B)) (g := aux_sym_6936 P m J (.id B) (Nat.cast ∘ n)) (M : B)
    (by rw [map_natCast]; exact isUnit_of_dvd_unit (Nat.cast_dvd_cast d) (det_lem_29 gi.2.2).1)
  obtain ⟨E, e1, e2⟩ := aux_sym_2206.R.aux_sym_158 _ _ _ ((aux_sym_2206.R.iff_of_ring_hom_lem_34 aux_sym_3994 _).2 (aux_sym_6390.E.aux_lem_114 (RingHom.etale_algebraMap.2 (.of_isLocalizationAway (M : B)))
    (l ▸ aux_sym_4369))) 0 (.inl rfl)
  obtain ⟨e, aux_sym_7858, aux_sym_755⟩ := e2 V θ (by simp)
  obtain ⟨aux_sym_6595, -, aux_sym_8197, -⟩ := e1 e aux_sym_7858
  obtain ⟨r, r1, r2⟩ := aux_lem_12688 hy aux_sym_4369 gi.1 (V.subtype.comp θ) complex_lem_339 (by
    have := h.2
    rwa [show aux_sym_7426 (fun i => (y i : ℂ)) = _ from (congrArg (Matrix.map · V.subtype) b).symm] at this)
  have l := IsLocalization.Away.lift_comp (S := Localization.Away e) (g := θ) e (aux_sym_755 ▸ isUnit_one)
  exact ⟨e, _, sub_eq_zero.1 (by simpa using aux_sym_6595), aux_sym_8197, RingHom.ext fun _ => RingHom.congr_fun l _, r2 _ _ (.of_ne_zero fun o => r1 (by
    rw [← l, RingHom.comp_apply, RingHom.comp_apply, o, map_zero, map_zero]))⟩
omit hy [Algebra.FiniteType ℤ B] in
theorem aux_sym_240 (M0 : M ≠ 0) {t : Fin s.m → ℂ} (ht : AlgebraicIndependent ℤ t) : ∃ ε : B →+* ℂ, Function.Injective ε := by
  have l := powers_le_nonZeroDivisors_of_noZeroDivisors (Nat.cast_ne_zero (R := B) |>.2 M0)
  have := IsLocalization.isDomain_localization l
  obtain ⟨y, -, e⟩ := aux_sym_2206.R.aux_sym_8060 aux_sym_3994 (aeval t).toRingHom Ideal.isPrime_bot (((RingHom.injective_iff_ker_eq_bot _).1
    ((injective_iff_map_eq_zero _).2 fun a o => by_contra fun z => (aux_sym_2206.R.aux_sym_7756 aux_sym_3994 (.of_ne_zero z)).ne_zero o)).trans
      ((RingHom.injective_iff_ker_eq_bot _).1 ht).symm)
  exact ⟨y.comp (algebraMap _ _), ((RingHom.injective_iff_ker_eq_bot y).2 e).comp (IsLocalization.injective _ l)⟩

end aux_sym_4729.C.aux_sym_9112
