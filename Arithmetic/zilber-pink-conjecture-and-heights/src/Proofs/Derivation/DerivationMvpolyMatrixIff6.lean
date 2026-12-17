import Proofs.Derivation.DerivationKaehlerPolyNeZero
import Proofs.Derivation.DerivationMatrixIdealEq
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.aux_sym_5200
open Matrix MvPowerSeries aux_sym_4504 aux_sym_4504.aux_sym_6424 aux_sym_4504.aux_sym_5200
open W.aux_sym_3091 (mono aux_sym_6646 aux_sym_357 aux_sym_256)

theorem aux_lem_361 (ρ α β : Type) [Fintype ρ] [Fintype α] [Fintype β] : ∃ K : ℕ, ∀ (B : ℝ) (M : Matrix ρ (Option α) ℂ)
    (M' : Matrix ρ β ℂ) (x : α → ℂ), 1 ≤ B → (∀ i j, aux_sym_7169 B (M i j)) → (∀ i j, aux_sym_7169 B (M' i j)) →
    (∀ u, (∃ c, M *ᵥ u = M' *ᵥ c) ↔ ∀ i, u (some i) = u none * x i) → ∀ i, aux_sym_7169 (K * B) (x i) := by
  obtain ⟨K, h⟩ := proj ρ (Option α) β
  set r := Fintype.card (Option α)
  refine ⟨r * (K + r), fun B M M' x aux_sym_10729 a b c i => ?_⟩
  obtain ⟨L, l1, aux_sym_1247⟩ := h B M M' aux_sym_10729 a b
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := aux_sym_357 (j := none) (aux_sym_6646 _ _ L _ r (by positivity) l1
    ((Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℂ).le) (fun o => o.elim 1 x)
    (congrFun ((aux_sym_1247 _).1 ((c _).2 fun i => (one_mul _).symm)))) one_ne_zero
  refine aux_lem_27985 ⟨_, v0, v2 none, (c v).1 ((aux_sym_1247 v).2 (funext v1)) i ▸ v2 _⟩ ?_
  have aux_sym_6612 : (0 : ℝ) ≤ r := r.cast_nonneg
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left aux_sym_10729 (mul_nonneg aux_sym_6612 aux_sym_6612)]

section
variable {A : Type} [CommRing A]
theorem mem_of_ideal_lem_68 (D : aux_sym_10287 A) {I : Ideal A} (k : ℕ) {f : A} (h : f ∈ I ^ (k + 1)) : D f ∈ I ^ k := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at h
    refine Submodule.mul_induction_on h (fun a ha b hb => ?_) fun a b ha hb => by rw [map_add]; exact add_mem ha hb
    rw [aux_eq_lem_2000]
    exact add_mem (aux_mem_lem_1848 ha (ih hb)) (Ideal.mul_mem_right _ _ hb)
theorem sum_eq_lem_639 {κ : Type} [Fintype κ] (c : κ → A) (d : κ → aux_sym_10287 A) : ∃ D : aux_sym_10287 A, ∀ f, D f = ∑ j, c j * d j f :=
  ⟨∑ j, c j • d j, fun f => (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := A) (M := A)) (fun j => c j • d j) _) f).trans (Finset.sum_apply _ _ _)⟩
theorem aux_sym_6454 {σ : Type} [Fintype σ] {k : ℕ} {f : MvPowerSeries σ A} : f ∈ aux_sym_2169 σ A ^ k ↔ ∀ ν : σ →₀ ℕ, ν.degree < k → coeff ν f = 0 := by
  have := aux_lem_614 (σ := σ) (⊥ : Ideal A) k f
  rw [Ideal.map_bot, bot_sup_eq] at this
  refine this.trans (forall_congr' fun ν => ?_)
  by_cases h : ν.degree < k
  · rw [← Ideal.zero_eq_bot, zero_pow (by omega), Ideal.zero_eq_bot, Ideal.mem_bot, imp_iff_right h]
  · simp [h, Nat.sub_eq_zero_of_le (not_lt.1 h)]
end

variable (s : AuxStruct242) {d : ℕ}
def aux_sym_3127 (W : aux_sym_3583 s.s.N (aux_sym_4890 d ℂ)) (a : aux_sym_3583 s.s.N ℂ) (c : Fin d → aux_sym_4890 d ℂ) : Prop := ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 →
  (ex s.H (-W) *ᵥ (C ∘ a)) i - ∑ j, c j * aux_decl_266 j (W i) ∈ aux_sym_2169 (Fin d) ℂ ^ 3
theorem complex_lem_238 : AuxStruct77 s.H s.μ ℂ := (aux_sym_3297 s).map (algebraMap ℚ ℂ)
variable {s} {Λ : aux_sym_5566.AuxStruct24 s.l} {q : aux_sym_5046 s.s.N ℂ} {W Z : aux_sym_3583 s.s.N (aux_sym_4890 d ℂ)} {a b : aux_sym_3583 s.s.N ℂ} {c : Fin d → aux_sym_4890 d ℂ}
theorem aux_lem_16412 {A B : Type} [CommRing A] [CommRing B] {u : aux_sym_3583 s.s.N A} {v : aux_sym_3583 s.s.N B} (h : AuxNs1402 s.H s.μ Λ u)
    (e : ∀ i, u i = 0 → v i = 0) : AuxNs1402 s.H s.μ Λ v := fun i z => h i (mt (e i) z)
theorem aux_lem_9001 {A : Type} [CommRing A] {u : aux_sym_3583 s.s.N A} (h : AuxNs1402 s.H s.μ Λ u) : AuxNs1402 s.H s.μ ⊤ u := fun i z => ⟨(h i z).1, trivial⟩

theorem aux_iff_lem_1665 (hq : Lie.AuxNs120 s.H.L q) (hW : AuxNs1402 s.H s.μ ⊤ W) (aux_sym_5944 : AuxNs1402 s.H s.μ ⊤ Z)
    (f : AuxNs6441 s.H s.μ (ex s.H (-Z) * q.map C * ex s.H W)) : aux_sym_3127 s W a c ↔ aux_sym_3127 s Z (q *ᵥ a) c := by
  have G : AuxStruct77 s.H s.μ (aux_sym_4890 d ℂ) := (complex_lem_238 s).map C
  have h_step_54634 : AuxNs1402 s.H s.μ ⊤ (-Z) := aux_lem_16412 aux_sym_5944 fun i => neg_eq_zero.2
  have h_step_46635 : AuxNs1402 s.H s.μ ⊤ (-W) := aux_lem_16412 hW fun i => neg_eq_zero.2
  obtain ⟨k, hk⟩ : ∃ k, k = ex s.H (-Z) * q.map C * ex s.H W := ⟨_, rfl⟩
  have aux_sym_1197 : auxDef_3608 s.H ⊤ k := hk ▸ aux_lem_31527 (aux_lem_31527 (G.aux_lem_4144 h_step_54634) (of_ring_hom_lem_48 (g := q) (Λ := ⊤) ⟨hq, fun _ _ _ => trivial⟩ C)) (G.aux_lem_4144 hW)
  rw [← hk] at f
  have h1 : ∀ j i, s.H.wt i ⬝ᵥ s.μ = -1 → (k *ᵥ (aux_decl_266 j ∘ W)) i = aux_decl_266 j (Z i) := fun j i w => by
    have l1 : AuxNs1402 s.H s.μ ⊤ (aux_decl_266 j ∘ (-Z)) := aux_lem_16412 h_step_54634 fun i e => (congrArg (aux_decl_266 j) e).trans (map_zero _)
    have e : k.map (aux_decl_266 j) = ad s.H.L _ (k *ᵥ (aux_decl_266 j ∘ W) + aux_decl_266 j ∘ (-Z)) * k := by
      rw [L.aux_sym_5935, add_mul, ← aux_sym_1197.1.2, hk, aux_eq_lem_12750, aux_eq_lem_12750, aux_lem_2763 G _ h_step_54634 l1, aux_lem_2763 G _ hW (aux_lem_16412 hW fun i e =>
        (congrArg (aux_decl_266 j) e).trans (map_zero _)), show (q.map C).map (aux_decl_266 j) = 0 from Matrix.ext fun _ _ => aux_eq_zero_lem_644 j _,
        (G.aux_lem_4144 h_step_54634).1.2, G.aux_lem_1198 h_step_54634 l1]
      noncomm_ring
    have := G.aux_sym_8367 (aux_iff_lem_1697.1 (of_det_lem_7 f (det_lem_27 aux_sym_1197).isRegular (e ▸ show AuxNs6441 s.H s.μ (k.map (aux_decl_266 j)) from fun a b h => (congrArg (aux_decl_266 j) (f a b h)).trans (map_zero _)))) i
    refine eq_of_add_neg_eq_zero ((congrArg _ (map_neg (aux_decl_266 j) (Z i)).symm).trans (by_contra fun z => ?_))
    have : 0 ≤ s.H.wt i ⬝ᵥ s.μ := this z
    omega
  have h2 : ∀ {g : aux_sym_5046 _ (aux_sym_4890 d ℂ)} {v}, AuxNs6441 s.H s.μ g → (∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → v i ∈ aux_sym_2169 (Fin d) ℂ ^ 3) →
      ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (g *ᵥ v) i ∈ aux_sym_2169 (Fin d) ℂ ^ 3 := fun f h i w => aux_sym_5080 _ _ fun j z => h j (by
    have := not_lt.1 (mt (f i j) z)
    have := abs_le.1 (G.w j)
    omega)
  let v := ex s.H (-W) *ᵥ (C ∘ a) - ∑ j, c j • (aux_decl_266 j ∘ W)
  have h3 : ∀ i, v i = (ex s.H (-W) *ᵥ (C ∘ a)) i - ∑ j, c j * aux_decl_266 j (W i) := fun i => by simp [v]
  have h4 : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (k *ᵥ v) i = (ex s.H (-Z) *ᵥ (C ∘ (q *ᵥ a))) i - ∑ j, c j * aux_decl_266 j (Z i) := fun i w => by
    have := G.aux_eq_lem_14751 h_step_46635
    rw [neg_neg] at this
    rw [mulVec_sub, mulVec_sum, Pi.sub_apply, Finset.sum_apply]
    simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, h1 _ i w]
    rw [mulVec_mulVec, hk, mul_assoc, this, mul_one, ← mulVec_mulVec, aux_eq_lem_1058]
  refine ⟨fun h i w => h4 i w ▸ h2 f (fun i w => (h3 i).symm ▸ h i w) i w, fun h i w => ?_⟩
  have := h2 (aux_lem_100 f (det_lem_27 aux_sym_1197)) (fun i w => (h4 i w).symm ▸ h i w) i w
  rwa [mulVec_mulVec, nonsing_inv_mul _ (det_lem_27 aux_sym_1197), one_mulVec, h3] at this

section
variable (hd : aux_decl_102 s Λ = d) (aux_sym_5944 : AuxNs1402 s.H s.μ Λ Z)
  (inj : Function.Injective (of fun a k => coeff (Finsupp.single k 1) (Z a)).mulVec)
include hd aux_sym_5944 inj

theorem aux_sym_4680 {v : aux_sym_3583 s.s.N (aux_sym_4890 d ℂ)} (h : AuxNs1402 s.H s.μ Λ v) : ∃ c : Fin d → aux_sym_4890 d ℂ, ∀ i, v i = ∑ j, c j * aux_decl_266 j (Z i) := by
  have e := (Finite.equivFinOfCardEq hd).symm
  have sj : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ → ∃ a, (e a).1 = i := fun i w =>
    (e.surjective ⟨i, w⟩).imp fun _ => congrArg Subtype.val
  have z : ∀ i, ¬ (s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ) → Z i = 0 := fun i h => by_contra fun y => h (aux_sym_5944 i y)
  have u : IsUnit (of fun a j => aux_decl_266 j (Z (e a).1)).det := by
    rw [isUnit_iff_constantCoeff, RingHom.map_det, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit,
      show constantCoeff.mapMatrix (of fun a j => aux_decl_266 j (Z (e a).1)) = of fun a j => coeff (Finsupp.single j 1) (Z (e a).1) from
        Matrix.ext fun a j => show constantCoeff (pderiv j (Z (e a).1)) = _ by simpa using coeff_pderiv (i := j) (Z (e a).1) 0]
    refine fun x y l => inj (funext fun i => ?_)
    by_cases w : s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ
    · obtain ⟨a, rfl⟩ := sj i w
      exact congrFun l a
    · simp [mulVec, dotProduct, z i w]
  obtain ⟨c, hc⟩ : ∃ c, (of fun a j => aux_decl_266 j (Z (e a).1)) *ᵥ c = fun a => v (e a).1 :=
    ⟨(of fun a j => aux_decl_266 j (Z (e a).1))⁻¹ *ᵥ fun a => v (e a).1, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩
  refine ⟨c, fun i => ?_⟩
  by_cases w : s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ
  · obtain ⟨a, rfl⟩ := sj i w
    rw [← show _ = v (e a).1 from congrFun hc a]
    simp only [mulVec, dotProduct, of_apply, mul_comm]
  · simp only [z i w, show v i = 0 from by_contra fun y => w (h i y), map_zero, mul_zero, Finset.sum_const_zero]

theorem aux_sym_597 (aux_sym_8455 : ∀ i, constantCoeff (Z i) = 0) {i} (h : (ex s.H (-Z) *ᵥ (C ∘ b)) i ∈ aux_sym_2169 (Fin d) ℂ ^ 3) {Y : aux_sym_3583 s.s.N ℂ}
    (hY : AuxNs1402 s.H s.μ Λ Y) : (ex s.H Y *ᵥ b) i = 0 := by
  have G : AuxStruct77 s.H s.μ (aux_sym_4890 d ℂ) := (complex_lem_238 s).map C
  have aux_sym_4378 : AuxNs1402 s.H s.μ Λ (C ∘ Y : aux_sym_3583 _ (aux_sym_4890 d ℂ)) := aux_lem_16412 hY fun i e => (congrArg C e).trans (map_zero _)
  obtain ⟨c, hc⟩ := aux_sym_4680 hd aux_sym_5944 inj (v := -(C ∘ Y)) (aux_lem_16412 aux_sym_4378 fun i => neg_eq_zero.2)
  obtain ⟨D, hD⟩ := sum_eq_lem_639 c aux_decl_266
  have e : D ∘ (-Z) = C ∘ Y := funext fun i => (map_neg D _).trans (by rw [hD, ← hc]; exact neg_neg _)
  have st : ∀ b : aux_sym_3583 _ ℂ, D ((ex s.H (-Z) *ᵥ (C ∘ b)) i) = (ex s.H (-Z) *ᵥ (C ∘ (ad s.H.L ℂ Y *ᵥ b))) i := fun b => by
    have := congrFun (aux_lem_25126 D (ex s.H (-Z)) (C ∘ b)) i
    rwa [aux_lem_2763 G D (Z := -Z) (aux_lem_16412 aux_sym_5944 fun i => neg_eq_zero.2) (e ▸ aux_sym_4378), e, show D ∘ C ∘ b = 0 from funext fun j => by simp [hD, aux_eq_zero_lem_644],
      mulVec_zero, add_zero, ← mulVec_mulVec, aux_eq_lem_10227, aux_eq_lem_1058] at this
  have c0 : ∀ (b : aux_sym_3583 _ ℂ) k, (ex s.H (-Z) *ᵥ (C ∘ b)) i ∈ aux_sym_2169 (Fin d) ℂ ^ (k + 1) → b i = 0 := fun b k h => by
    have := congrFun (aux_eq_lem_1058 constantCoeff (ex s.H (-Z)) (C ∘ b)) i
    rw [G.aux_eq_lem_8174, show constantCoeff ∘ (-Z) = 0 from funext fun j => by simp [aux_sym_8455],
      show ex s.H (0 : aux_sym_3583 _ ℂ) = 1 by simp [ex, L.aux_eq_zero_lem_1359], one_mulVec] at this
    exact (constantCoeff_C _).symm.trans (this.trans (aux_sym_6454.1 h 0 (by simp)))
  have h1 := mem_of_ideal_lem_68 D _ h
  rw [st] at h1
  have h2 := mem_of_ideal_lem_68 D _ h1
  rw [st] at h2
  simp only [ex, sq, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, Pi.add_apply, Pi.smul_apply, c0 _ _ h, c0 _ _ h1,
    c0 _ 0 h2, smul_zero, add_zero]

theorem aux_iff_lem_346 (aux_sym_8455 : ∀ i, constantCoeff (Z i) = 0) : aux_sym_6854 s Λ b ↔ ∃ c, aux_sym_3127 s Z b c := by
  classical
  refine ⟨fun h => ?_, fun ⟨c, h⟩ Y hY i w => not_imp_comm.1 fun z => aux_sym_597 hd aux_sym_5944 inj aux_sym_8455 ?_ (aux_lem_16412 hY fun i => neg_eq_zero.2)⟩
  · refine (aux_sym_4680 hd aux_sym_5944 inj (v := fun i => if s.H.wt i ⬝ᵥ s.μ = -1 then (ex s.H (-Z) *ᵥ (C ∘ b)) i else 0) fun i z => ?_).imp
      fun c hc i w => by rw [← hc, if_pos w, sub_self]; exact zero_mem _
    obtain ⟨w, z⟩ := ite_ne_right_iff.1 z
    refine ⟨w, by_contra fun y => z ?_⟩
    let U : aux_sym_3583 s.s.N (MvPolynomial (Fin s.s.N) ℂ) := fun a => if s.H.wt a ⬝ᵥ s.μ = -1 ∧ s.H.wt a ∈ Λ then .X a else 0
    have ev : ∀ {T : Type} [CommRing T] (τ : MvPolynomial (Fin s.s.N) ℂ →+* T), τ ((ex s.H (-U) *ᵥ (MvPolynomial.C ∘ b)) i) =
        (ex s.H (-(τ ∘ U)) *ᵥ (τ ∘ MvPolynomial.C ∘ b)) i := fun τ => by
      have := congrFun (aux_eq_lem_1058 τ (ex s.H (-U)) (MvPolynomial.C ∘ b)) i
      rw [((complex_lem_238 s).map MvPolynomial.C).aux_eq_lem_8174, show τ ∘ (-U) = -(τ ∘ U) from funext fun j => map_neg τ _] at this
      exact this.symm
    have P0 : (ex s.H (-U) *ᵥ (MvPolynomial.C ∘ b)) i = 0 := MvPolynomial.funext fun x => by
      rw [ev, map_zero, show MvPolynomial.eval x ∘ MvPolynomial.C ∘ b = b from funext fun j => MvPolynomial.eval_C _]
      exact by_contra fun z => y (h _ (fun a e => by_contra fun n => e (by simp [U, n])) i w z)
    have := ev (MvPolynomial.eval₂Hom C Z)
    rw [P0, map_zero, show MvPolynomial.eval₂Hom C Z ∘ MvPolynomial.C ∘ b = C ∘ b from funext fun j =>
      MvPolynomial.eval₂Hom_C _ _ _, show MvPolynomial.eval₂Hom C Z ∘ U = Z from funext fun a => by
        simp only [U, Function.comp_apply]
        split_ifs with n
        · exact MvPolynomial.eval₂Hom_X' _ _ _
        · exact (map_zero _).trans (by_contra fun e => n (aux_sym_5944 a (Ne.symm e)))] at this
    exact this.symm
  · simpa [show Z i = 0 from by_contra fun y => z (aux_sym_5944 i y).2] using h i w
end

variable (d) in
abbrev aux_sym_235 := {ν : Fin d →₀ ℕ // ν.degree < 3}
instance : Fintype (aux_sym_235 d) := (Finsupp.finite_of_degree_lt 3).fintype
variable (s d) in
abbrev aux_sym_4500 := {i // s.H.wt i ⬝ᵥ s.μ = -1} × aux_sym_235 d
variable (W) in
def M₁ : Matrix (aux_sym_4500 s d) (Fin s.s.N) ℂ := of fun z a => coeff z.2.1 (ex s.H (-W) z.1.1 a)
variable (W) in
def M₂ : Matrix (aux_sym_4500 s d) (Fin d × aux_sym_235 d) ℂ := of fun z y => coeff z.2.1 (monomial y.2.1 1 * aux_decl_266 y.1 (W z.1.1))
def aux_decl_444 (c : Fin d × aux_sym_235 d → ℂ) (j : Fin d) : aux_sym_4890 d ℂ := ∑ ν : aux_sym_235 d, C (c (j, ν)) * monomial ν.1 1
theorem aux_iff_lem_190 {c} : aux_sym_3127 s W a (aux_decl_444 c) ↔ M₁ W *ᵥ a = M₂ W *ᵥ c := by
  simp only [aux_sym_3127, aux_sym_6454, funext_iff, Prod.forall, Subtype.forall, map_sub, sub_eq_zero, M₁, M₂, aux_decl_444, mulVec, dotProduct, of_apply,
    map_sum, Function.comp_apply, coeff_mul_C, Finset.sum_mul, mul_assoc, coeff_C_mul, Fintype.sum_prod_type, mul_comm (c _)]
theorem exists_of_complex_lem_41 (c : Fin d → aux_sym_4890 d ℂ) : ∃ c', ∀ (W : aux_sym_3583 s.s.N _) a, aux_sym_3127 s W a c → aux_sym_3127 s W a (aux_decl_444 c') := by
  refine ⟨fun y => coeff y.2.1 (c y.1), fun W a h i w => ?_⟩
  have := add_mem (h i w) (sum_mem (t := Finset.univ) fun j _ => Ideal.mul_mem_right (aux_decl_266 j (W i)) _
    (show c j - aux_decl_444 (fun y => coeff y.2.1 (c y.1)) j ∈ _ from aux_sym_6454.2 fun ν e => by
      rw [map_sub, aux_decl_444, map_sum, Finset.sum_eq_single ⟨ν, e⟩ (fun ν' _ n => by
        rw [coeff_C_mul, coeff_monomial_ne fun e => n (Subtype.ext e.symm), mul_zero]) (by simp), coeff_C_mul,
        coeff_monomial_same, mul_one, sub_self]))
  simpa only [sub_mul, Finset.sum_sub_distrib, sub_add_sub_cancel] using this

variable (s d) in
theorem small : ∃ c : ℕ, ∀ (X : ℝ) (W : aux_sym_3583 s.s.N (aux_sym_4890 d ℂ)), 2 ≤ X → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → aux_sym_7169 X ((W i).coeff ν)) →
    (∀ i j, aux_sym_7169 (X ^ c) (M₁ W i j)) ∧ ∀ i j, aux_sym_7169 (X ^ c) (M₂ W i j) := by
  let ι := {z : ℝ × aux_sym_3583 s.s.N (aux_sym_4890 d ℂ) // 2 ≤ z.1 ∧ ∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → aux_sym_7169 z.1 ((z.2 i).coeff ν)}
  have hX : ∀ i : ι, 2 ≤ i.1.1 := fun i => i.2.1
  have a : aux_sym_10141 (aux_sym_9608 (Fin d) (AuxStruct153 hX) (3 + 1)) fun i => i.1.2 := fun a ν e =>
    ⟨1, fun i => by rw [pow_one]; exact i.2.2 a ν (Nat.le_of_lt_succ e)⟩
  have b := aux_sym_10141.ad (H := s.H) (v := fun i : ι => -i.1.2) fun x => neg_mem (aux_mem_lem_542 (Nat.le_succ 3) (a x))
  have e : aux_sym_10389 (aux_sym_9608 (Fin d) (AuxStruct153 hX) 3) fun i => ex s.H (-i.1.2) := fun x y => by
    simp only [ex, sq]
    exact add_mem (add_mem (aux_lem_15089 x y) (b x y)) (mul_mem (mem_of_complex_lem_196 hX (b := fun _ => Ring.inverse 2) (ofNat_mem _ 2)
      (funext fun _ => (mul_comm _ _).trans ((complex_lem_238 s).map C).aux_sym_105)) (b.mul b x y))
  obtain ⟨c, hc⟩ := aux_sym_4795 hX (fun (z : aux_sym_4500 s d × (Fin s.s.N ⊕ Fin d × aux_sym_235 d)) i => z.2.elim (M₁ i.1.2 z.1) (M₂ i.1.2 z.1)) (by
    rintro ⟨z, y | y⟩
    · exact e _ _ _ z.2.2
    · exact mul_mem (mem_of_complex_lem_163 y.2.1 (one_mem _)) (mvpoly_mem_lem_25 y.1 (a z.1.1)) _ z.2.2)
  exact ⟨c, fun X W h h' => ⟨fun i j => hc (i, .inl j) ⟨(X, W), h, h'⟩, fun i j => hc (i, .inr j) ⟨(X, W), h, h'⟩⟩⟩

theorem aux_lem_25888 : matrixComplexCoeffDef_3 := fun s hs => by
  choose c hc using small s
  choose K hK using fun d => proj (aux_sym_4500 s d) (Fin s.s.N) (Fin d × aux_sym_235 d)
  choose K' hK' using fun d => aux_lem_361 (aux_sym_4500 s d ⊕ aux_sym_4500 s d) (Fin s.s.N) (Fin d × aux_sym_235 d)
  obtain ⟨n, hn⟩ := Finite.exists_le fun d : Fin (s.s.N + 1) => c d + K d + K' d
  refine ⟨n, fun X Λ q W Z aux_sym_5471 hq hW aux_sym_5944 h0 inj f hW' => ?_⟩
  have n1 : c (aux_decl_102 s Λ) + K (aux_decl_102 s Λ) + K' (aux_decl_102 s Λ) ≤ n :=
    hn ⟨aux_decl_102 s Λ, Nat.lt_succ_of_le ((Finite.card_subtype_le _).trans (Nat.card_fin _).le)⟩
  have aux_sym_8729 : 1 ≤ X := by linarith
  have aux_sym_2926 : ∀ k : ℕ, c (aux_decl_102 s Λ) + k ≤ n → k * X ^ c (aux_decl_102 s Λ) ≤ X ^ n := fun k h => by
    linarith [aux_sym_9569 aux_sym_5471 k (c (aux_decl_102 s Λ)), pow_le_pow_right₀ aux_sym_8729 h]
  have t1 := fun a c => aux_iff_lem_1665 (a := a) (c := c) hq hW (aux_lem_9001 aux_sym_5944) f
  have t2 := fun b => aux_iff_lem_346 (b := b) rfl aux_sym_5944 inj fun i => (h0 i).2
  obtain ⟨aux_sym_3055, aux_sym_2416⟩ := hc _ X W aux_sym_5471 hW'
  refine ⟨?_, fun e hZ' i j => ?_⟩
  · obtain ⟨L, l1, aux_sym_1247⟩ := hK _ _ _ _ (one_le_pow₀ aux_sym_8729) aux_sym_3055 aux_sym_2416
    refine ⟨L, fun i j => aux_lem_8869 (mono (l1 i j) (aux_sym_2926 _ (by omega))) (by positivity), fun a => ?_⟩
    simp only [← aux_sym_1247, ← aux_iff_lem_190, t2, ← t1]
    exact ⟨fun ⟨c, h⟩ => (exists_of_complex_lem_41 c).imp fun _ e => e _ _ h, fun ⟨c, h⟩ => ⟨_, h⟩⟩
  obtain ⟨aux_sym_7014, aux_sym_619⟩ := hc _ X Z aux_sym_5471 hZ'
  have q0 : aux_sym_7169 (X ^ c (aux_decl_102 s Λ)) 0 := aux_lem_8869 aux_sym_256 (by positivity)
  refine aux_lem_27985 (hK' _ _ (of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)))
    (fromRows (M₂ W) (M₂ Z)) (fun i => q i j) (one_le_pow₀ aux_sym_8729) ?_ ?_ (fun u => ?_) i) (aux_sym_2926 _ (by omega))
  · rintro (r | r) (_ | a)
    exacts [aux_sym_3055 _ _, q0, q0, aux_sym_7014 _ _]
  · rintro (r | r) a
    exacts [aux_sym_2416 _ _, aux_sym_619 _ _]
  have m : of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)) *ᵥ u =
      Sum.elim (M₁ W *ᵥ Pi.single j (u none)) (M₁ Z *ᵥ (u ∘ some)) := funext (by
    clear * -
    rintro (r | r) <;> simp only [mulVec, dotProduct, Fintype.sum_option, Pi.single_apply, Sum.elim_inl, Sum.elim_inr, of_apply] <;>
      simp)
  have m' : (∀ i, u (some i) = u none * q i j) ↔ u ∘ some = q *ᵥ Pi.single j (u none) := by
    simp [funext_iff, mulVec, dotProduct, Pi.single_apply, mul_comm]
  simp only [m, m', fromRows_mulVec, Sum.elim_eq_iff, ← aux_iff_lem_190]
  constructor
  · rintro ⟨c, h1, h2⟩
    refine sub_eq_zero.1 (hs _ fun Y hY i w => aux_sym_597 rfl aux_sym_5944 inj (fun i => (h0 i).2) ?_ (e ▸ hY))
    have := sub_mem (h2 i w) ((t1 _ _).1 h1 i w)
    rwa [sub_sub_sub_cancel_right, ← Pi.sub_apply, ← mulVec_sub, show C ∘ u ∘ some - C ∘ (q *ᵥ Pi.single j (u none)) =
      C ∘ (u ∘ some - q *ᵥ Pi.single j (u none)) from funext fun a => (map_sub _ _ _).symm] at this
  · intro h
    obtain ⟨c, h1⟩ := (t2 (u ∘ some)).1 fun _ _ _ _ _ => e ▸ trivial
    exact (exists_of_complex_lem_41 c).imp fun _ e => ⟨e _ _ ((t1 _ _).2 (h ▸ h1)), e _ _ h1⟩

end aux_sym_6671.aux_sym_5162.aux_sym_5200
