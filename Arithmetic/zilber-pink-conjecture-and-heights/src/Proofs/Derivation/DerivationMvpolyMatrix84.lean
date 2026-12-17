import Proofs.Derivation.DerivationMvpolyMatrix87
import Proofs.Derivation.DerivationMvpolyMatrix85
import Proofs.MvPolynomial.MvpolyPolyIdealIff3

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace aux_sym_4729.C.aux_sym_9112
open Matrix MvPolynomial aux_sym_6671 aux_sym_6671.aux_sym_7961 K K.P AuxNs924
open AuxNs6498 (AuxNs38)
open Ideal.Quotient (mk)
attribute [local irreducible] aux_sym_9569
variable {c : Sc} {s : AuxNs38} {σ τ B U U' : Type} [Fintype σ] [Fintype τ] [CommRing B] [CommRing U] [CommRing U'] {R m : ℕ} {ρ : σ → B}
  {P : aux_sym_6279 B s.N s.m} {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {υ : τ → U} {φ : B →+* U} {J : Fin s.N → Fin s.N × Fin s.N}
  {S : Finset (aux_sym_5046 s.N ℚ)}

variable (P φ) in
def mvpolyEvalDef_52 (y : aux_sym_3093 s → U) (z : Fin s.N → U) (Q : MvPolynomial (Fin s.N) ℤ) : U := eval z (aux_sym_6682 (Int.castRingHom U) (aux_sym_7426 y) Q - map φ (P.τ Q))
theorem eq_of_ring_hom_lem_244 (ψ : U →+* U') (y z Q) : ψ (mvpolyEvalDef_52 P φ y z Q) = mvpolyEvalDef_52 P (ψ.comp φ) (ψ ∘ y) (ψ ∘ z) Q := by
  rw [mvpolyEvalDef_52, map_eval, map_sub, mvpoly_eq_of_ring_hom_lem_23, MvPolynomial.map_map]; rfl
theorem coeff_aeval_eq_lem_5 (y z Q) : mvpolyEvalDef_52 P φ y z Q = aeval (aux_sym_7426 y *ᵥ z) Q - ∑ e ∈ (P.τ Q).support, φ ((P.τ Q).coeff e) * ∏ i, z i ^ e i := by
  rw [mvpolyEvalDef_52, map_sub, eval_map, eval₂_eq' φ, aux_sym_6682, eval₂_comp_left, aeval_def]
  congr 2
  · exact RingHom.ext_int _ _
  · ext i; simp [mulVec, dotProduct]
theorem aux_eq_lem_12744 (y : aux_sym_3093 s → U) (i j) : aux_sym_7426 y i j = y (some (i, j)) := rfl
theorem of_prime_complex_lem {V : ValuationSubring ℂ} {p : ℕ} (hp : p.Prime) (v : V.valuation p < 1) {M : ℤ} (h : ¬(p : ℤ) ∣ M) : IsUnit (M : V) := by
  obtain ⟨a, b, e⟩ := ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 h).map (Int.castRingHom V)
  exact isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left fun u =>
    v.ne (by simpa using (V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_right u)))
section
variable [r : aux_sym_2733 c R 0] (aux_sym_10448 : aux_sym_270 s.L R)
include r aux_sym_10448
theorem aux_decl_113 : aux_sym_2733 c s.N 0 := ⟨aux_sym_10448.1.trans r.le⟩
theorem aux_sym_10119 (i j k) : aux_sym_2733 c (s.L.c i j k).natAbs 0 := ⟨(Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (aux_sym_10448.2 i j k))).trans r.le⟩
variable [aux_sym_2733 c (Fintype.card τ) 8] [aux_sym_2733 c m 0]
theorem det_lem_21 {g : aux_sym_5046 s.N U} (h : ∀ i j, AuxNs34 c υ (g i j) 9) :
    (∀ i j, AuxNs34 c υ (AuxNs3532 J g i j) 15) ∧ AuxNs34 c υ (aux_sym_6671.aux_sym_9261 s.L U).det 20 ∧ AuxNs34 c υ (detDef_11 m J g) 25 := by
  have := aux_decl_113 (c := c) aux_sym_10448
  have := aux_sym_10119 (c := c) aux_sym_10448
  have a (i j : Fin s.N) : AuxNs34 c υ (AuxNs3532 J g i j) 15 := by rw [AuxNs3532, of_apply]; exact .aux_decl_157 15
  have b (i j : Fin s.N) : AuxNs34 c υ (aux_sym_6671.aux_sym_9261 s.L U i j) 15 := by
    rw [show aux_sym_6671.aux_sym_9261 s.L U i j = ∑ p : Fin s.N × Fin s.N, (s.L.c i p.1 p.2 : U) * s.L.c j p.2 p.1 by
      simp [aux_sym_6671.aux_sym_9261, trace, mul_apply, Fintype.sum_prod_type]]
    exact .aux_decl_157 15
  exact ⟨a, .aux_decl_157 20, by rw [detDef_11]; exact .aux_decl_157 25⟩
variable (pd : mvpolyFinsetCoeffDef_7 R ρ P 𝒬) (hρ : ∀ i, AuxNs34 c υ (φ (ρ i)) 8) {n z : Fin s.N → U} {y : aux_sym_3093 s → U} (hy : ∀ j, AuxNs34 c υ (y j) 8)
include pd hρ
omit aux_sym_10448 in
theorem aux_lem_15401 {a : B} (h : aux_sym_10005 R ρ a) : AuxNs34 c ρ a 8 ∧ AuxNs34 c υ (φ a) 9 := by
  obtain ⟨f, p, rfl⟩ := h
  have := AuxNs34.aux_decl_53 (c := c) (υ := ρ) (j := 8) (n := ⟨pd.1.1.trans (aux_sym_5 c R 8)⟩) p
  exact ⟨this, this.ev φ hρ⟩
include hy
theorem aux_lem_16287 (hn : ∀ b, AuxNs34 c υ (n b) 9) (i) : AuxNs34 c υ (aux_sym_2835 P m J φ n y i) 30 := by
  have := aux_decl_113 (c := c) aux_sym_10448
  have := aux_sym_10119 (c := c) aux_sym_10448
  have := (det_lem_21 (m := m) (J := J) (g := aux_sym_7426 y) aux_sym_10448 fun i j => (hy _).up).2.2
  have (i : Fin s.N) := (aux_lem_15401 pd hρ (pd.2.2.1 i).1).2
  have (i j k : Fin s.N) := (aux_lem_15401 pd hρ ((pd.2.2.1 i).2 j k)).2
  rcases i with _ | b | ⟨_ | i, p⟩
  · rw [aux_sym_2835]; exact .aux_decl_157 30
  · rw [aux_sym_2835]; exact .aux_decl_157 30
  all_goals
    simp only [aux_sym_2835, Matrix.sub_apply, mul_apply, aux_sym_7426, of_apply, aux_sym_6279.ad, aux_decl_296, aux_sym_6671.ad, aux_sym_5325, diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.map_apply, Function.comp]
    exact .aux_decl_157 30
theorem aux_lem_8256 (hz : ∀ b, AuxNs34 c υ (z b) 8) {Q} (q : Q ∈ 𝒬) (h : aux_sym_1601 R Q) : AuxNs34 c υ (mvpolyEvalDef_52 P φ y z Q) 30 := by
  have := aux_decl_113 (c := c) aux_sym_10448
  have : AuxNs34 c υ (aeval (aux_sym_7426 y *ᵥ z) Q) 13 := AuxNs34.ev (.id U) (n := ⟨aux_sym_5 c _ 12⟩) (.aux_decl_53 (n := ⟨aux_sym_5 c _ 12⟩) h) fun t => by
    simp only [RingHom.id_apply, mulVec, dotProduct, aux_sym_7426, of_apply]; exact .aux_decl_157 12
  have d := (pd.2.2.2 Q q).1.trans r.le
  have : aux_sym_2733 c (P.τ Q).support.card 1 := ⟨(card_le_of_mvpoly_lem_16 (aux_sym_5 c _ 0) d).trans (c.aux_sym_212 0 1)⟩
  have := AuxNs34.aux_sym_39 (c := c) (υ := υ) (t := (P.τ Q).support) (f := fun e => φ ((P.τ Q).coeff e) * ∏ i, z i ^ e i) fun e u => by
    have := (aux_lem_15401 pd hρ ((pd.2.2.2 Q q).2 e)).2
    have (i : Fin s.N) : aux_sym_2733 c (e i) 0 := ⟨(monomial_le_degreeOf i u).trans ((degreeOf_le_totalDegree _ i).trans d)⟩
    exact .aux_decl_157 20
  rw [coeff_aeval_eq_lem_5]
  exact .aux_decl_157 30
theorem aux_sym_2287 (h : aux_sym_2835 P m J φ n y = 0) {d : Derivation ℤ U U} (z : ∀ b, d (n b) = 0) {b a} (hd : ∀ j, d (φ (P.t j)) = if b = j then 1 else 0)
    (cn : aux_sym_10149 P φ (aux_sym_7426 y) d a) : (∀ i, AuxNs34 c υ (d (φ (ρ i))) 9) ∧ (∀ i, AuxNs34 c υ (a i) 30) ∧ ∀ j, AuxNs34 c υ (d (y j)) 50 := by
  have := aux_decl_113 (c := c) aux_sym_10448
  have := aux_sym_10119 (c := c) aux_sym_10448
  have hg (i j : Fin s.N) : AuxNs34 c υ (aux_sym_7426 y i j) 9 := (hy _).up
  obtain ⟨_, _, -⟩ := det_lem_21 (m := m) (J := J) aux_sym_10448 hg
  have (i : Fin s.N) := (aux_lem_15401 pd hρ (pd.2.2.1 i).1).2
  have (i j : Fin s.N) := (aux_lem_15401 pd hρ (((pd.2.1 b).2.2 i).2 j)).2
  have e1 : P.aux_sym_281 φ d = (P.Γ b).map φ := by simp [aux_sym_6279.aux_sym_281, hd]
  have d1 (i : σ) : AuxNs34 c υ (d (φ (ρ i))) 9 := by
    rw [show d (φ (ρ i)) = φ (P.d b (ρ i)) by simp [cn.1 (ρ i), hd]]
    exact (aux_lem_15401 pd hρ ((pd.2.1 b).2.1 i)).2
  have (i : Fin s.N) := AuxNs34.aux_sym_1508 φ (n := ⟨aux_sym_5 c _ 9⟩) (aux_lem_15401 pd hρ (pd.2.2.1 i).1).1.up (fun t => (hρ t).up) d d1
  have u : y none * detDef_11 m J (aux_sym_7426 y) = 1 := sub_eq_zero.1 (congrFun h none)
  have d2 (i : Fin s.N) : AuxNs34 c υ (a i) 30 := by
    have e : a = (y none * (m * (2 * (aux_sym_6671.aux_sym_9261 s.L U).det) * (aux_sym_7426 y).det)) • (AuxNs3532 J (aux_sym_7426 y)).adjugate *ᵥ AuxNs3532 J (aux_sym_7426 y) *ᵥ a := by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, smul_smul, mul_assoc, mul_assoc _ (aux_sym_7426 y).det, ← detDef_11, u, one_smul]
    rw [e, eq_of_derivation_lem_533 (aux_sym_178 h) z cn, e1]
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, mul_apply, Matrix.map_apply, Pi.sub_apply, Function.comp, aux_eq_lem_12744]
    exact .aux_decl_157 30
  have d3 (p : Fin s.N × Fin s.N) : AuxNs34 c υ (d (y (some p))) 40 := by
    rw [show d (y (some p)) = (aux_sym_6671.ad s.L U a * aux_sym_7426 y) p.1 p.2 - (aux_sym_7426 y * P.aux_sym_281 φ d) p.1 p.2 from
      congrFun₂ (eq_sub_of_add_eq cn.2) p.1 p.2, e1, sum_eq_lem_541]
    simp only [mul_apply, Matrix.map_apply]
    exact .aux_decl_157 40
  refine ⟨d1, d2, Option.forall.2 ⟨?_, fun p => (d3 p).up⟩⟩
  have : aux_sym_2733 c (Fintype.card (Fin s.N × Fin s.N)) 8 := ⟨aux_sym_5 c _ 8⟩
  have : AuxNs34 c υ (d (detDef_11 m J (aux_sym_7426 y))) 44 := AuxNs34.aux_sym_1508 (x := fun p => y (some p)) (.id U) (n := ⟨aux_sym_5 c _ 40⟩)
    (det_lem_21 (g := aux_sym_7426 y) aux_sym_10448 fun i j => (AuxNs34.aux_sym_353 (υ := fun p => y (some p)) (i, j)).up).2.2.up (fun t => (hy _).up) d d3
  rw [d.leibniz_of_mul_eq_one u, smul_eq_mul]
  exact .aux_decl_157 50
end
theorem aux_lem_17447 {N : ℕ} (g : aux_sym_6058 N) (l : R ≤ N) (aux_sym_10448 : aux_sym_270 s.L R) (pd : mvpolyFinsetCoeffDef_7 R ρ P 𝒬) (ε : τ ≃ σ ⊕ aux_sym_3093 s) {n : Fin s.N → ℕ} (hn : ∀ b, n b ≤ N) :
    aux_sym_5771 (A 50 N) (Sum.elim (aux_sym_6936 P N J (.id B) (Nat.cast ∘ n) ∘ ρ) (aux_sym_6838 P N J (.id B) (Nat.cast ∘ n)) ∘ ε) := by
  classical
  have : aux_sym_2733 (aux_sym_10768 g) R 0 := ⟨l⟩
  have := aux_decl_113 (c := aux_sym_10768 g) aux_sym_10448
  have : aux_sym_2733 (aux_sym_10768 g) (Fintype.card σ) 0 := ⟨pd.1.1.trans l⟩
  have : aux_sym_2733 (aux_sym_10768 g) (Fintype.card τ) 8 := ⟨(Fintype.card_congr ε).trans_le (aux_sym_5 _ _ 8)⟩
  have (b : Fin s.N) : aux_sym_2733 (aux_sym_10768 g) (n b) 0 := ⟨hn b⟩
  have v (t) : AuxNs34 (aux_sym_10768 g) (Sum.elim (C ∘ ρ) X ∘ ε : _ → MvPolynomial (aux_sym_3093 s) B) (Sum.elim (C ∘ ρ) X t) 8 := ε.apply_symm_apply t ▸ .aux_sym_353 _
  choose f f1 f2 using fun i => (aux_lem_16287 (m := N) (J := J) (φ := C.comp (.id B)) (n := C ∘ Nat.cast ∘ n) (y := X) aux_sym_10448 pd
    (fun i => v (.inl i)) (fun j => v (.inr j)) (fun b => by simp only [Function.comp, map_natCast]; exact .aux_decl_157 9) i).toC
  refine ⟨aux_sym_5 (aux_sym_10768 g) _ 50, eq_top_iff.2 fun a _ => ?_, ?_⟩
  · rw [ε.surjective.range_comp]
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction a using MvPolynomial.induction_on with
    | C a =>
      change aux_sym_6936 P N J (.id B) (Nat.cast ∘ n) a ∈ _
      refine Subring.mem_comap.1 (Subring.closure_le.2 ?_ (pd.1.2.1.ge (Subring.mem_top a)))
      exact Set.range_subset_iff.2 fun i => Subring.subset_closure ⟨.inl i, rfl⟩
    | add p q u w => exact add_mem (u trivial) (w trivial)
    | mul_X p j u => exact mul_mem (u trivial) (Subring.subset_closure ⟨.inr j, rfl⟩)
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : (σ → ℂ) → Prop, Z = fun ξ => ∃ x : B →+* ℂ, ξ = x ∘ ρ := ⟨_, rfl⟩
  have aux_sym_7769 : aux_sym_7604 (A 50 N) fun ξ : τ → ℂ => Z (ξ ∘ ε.symm ∘ .inl) ∧ ∀ i, eval ξ (f i) = 0 := by
    have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 g) (aux_sym_5944 ▸ pd.1.2.2 : aux_sym_7604 R Z)).comp
    have := fun i => aux_sym_360.aux_sym_1783 (s := aux_sym_10768 g) (f1 i)
    exact aux_lem_13881 (aux_sym_10768 g) 50
  subst aux_sym_5944
  convert aux_sym_7769 using 2 with ξ
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨x.comp (aux_sym_6936 ..), funext fun i => by simp⟩, fun i => Eq.trans ?_ ((f2 i (x.comp (mk _))).symm.trans
      ((congrArg x (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩))).trans (map_zero x)))⟩
    exact congrArg (eval · (f i)) (funext fun t => by simp only [Function.comp]; cases ε t <;> rfl)
  · rintro ⟨⟨x, e⟩, h⟩
    have w : Sum.elim (x ∘ ρ) (ξ ∘ ε.symm ∘ .inr) ∘ ε = ξ := funext fun t => by
      rw [← e, ← Sum.comp_elim, ← Sum.comp_elim, Sum.elim_inl_inr]; simp
    generalize ξ ∘ ε.symm ∘ .inr = y at w
    have a : (eval₂Hom x y).comp C = x := RingHom.ext (eval₂Hom_C x y)
    have b : eval₂Hom x y ∘ X = y := funext (eval₂Hom_X' x y)
    obtain ⟨θ, rfl, rfl⟩ := aux_decl (P := P) (m := N) (J := J) (φ := .id B) (n := Nat.cast ∘ n) (y := y) x (funext fun i => by
      have := (of_ring_hom_lem_135 _ i).symm.trans (f2 i (eval₂Hom x y))
      rwa [← RingHom.comp_assoc, ← Function.comp_assoc, ← Function.comp_assoc _ _ ε, Sum.comp_elim, ← Function.comp_assoc _ _ ρ,
        ← RingHom.coe_comp, a, b, w, h] at this)
    exact ⟨θ, w.symm.trans (funext fun t => by simp only [Function.comp]; cases ε t <;> rfl)⟩
variable (g : aux_sym_6058 R) (aux_sym_10448 : aux_sym_270 s.L R) (hQ : ∀ Q ∈ 𝒬, aux_sym_1601 R Q)
include g aux_sym_10448 hQ
theorem nz (h : ∀ δ ∈ S, ∀ i j, aux_sym_1701 R (δ i j)) {p : ℕ} (l : A 4 R < p) (k : Type) [Field k] [CharP k p] : aux_sym_6166 𝒬 S k := fun δ d Q q e u => by
  have := aux_decl_113 (c := aux_sym_10768 g) aux_sym_10448
  have a : AuxNs30 ((aux_sym_10768 g).aux_sym_326 2) (map (Int.castRingHom ℚ) Q) := aux_sym_2248 ⟨(Finset.sup_mono (support_map_subset _ _)).trans (hQ Q q).1,
    fun m => by rw [coeff_map]; exact aux_lem_17504 ((hQ Q q).2 m) (aux_sym_105 g)⟩ (aux_sym_5 _ R 2)
  have b := aux_sym_4970.aux_lem_26662 (aux_sym_2248 (of_mvpoly_card_lem_2 (f := δ.map C *ᵥ X) (aux_sym_5 _ _ 2) (aux_sym_5 _ _ 2) (aux_sym_105 ((aux_sym_10768 g).aux_sym_8675 2)) (fun t => aux_sym_2248 (sum_of_card_lem_2 (aux_sym_5 _ _ 1)
    fun j _ => aux_sym_2248 (aux_lem_8308 (aux_sym_5 (aux_sym_10768 g) _ 0) (mvpoly_lem_295 (h δ d t j)) (aux_sym_10128 (aux_sym_105 g) j) (aux_sym_105 g)) ((aux_sym_10768 g).aux_sym_212 0 8)) ((aux_sym_10768 g).aux_sym_212 1 4)) a)
    ((aux_sym_10768 g).aux_sym_212 2 28)) (aux_sym_2248 a (aux_sym_10768 g).up) (aux_sym_105 ((aux_sym_10768 g).aux_sym_8675 3))
  rw [show bind₁ _ _ = _ from (mvpoly_eq_lem_126 δ Q).symm] at b
  have := ((AuxNs366.aux_sym_1298 _ _ (aux_sym_2284 (Rat.castHom ℂ) ((aux_sym_2248 b ((aux_sym_10768 g).aux_sym_212 3 8)).2 e))).2.2.2.2.2.2 _ rfl).2
  exact Rat.num_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd ((CharP.intCast_eq_zero_iff k p _).1 u) (this.trans_lt (Int.ofNat_lt.2 l)))
variable (pd : mvpolyFinsetCoeffDef_7 R ρ P 𝒬)
include pd
theorem complex_iff_lem_59 : ∃ Φ : (Fin s.N → Fin s.N × Fin s.N) → ((σ → ℂ) × (Fin s.N → ℂ)) × (aux_sym_3093 s → ℂ) → Prop, (∀ J, aux_sym_7604 (A 50 R) (Φ J)) ∧
    ∀ J ε n y, aux_sym_9970 P J 𝒬 ε n y ↔ Φ J ((ε ∘ ρ, n), y) := by
  classical
  have := aux_decl_113 (c := aux_sym_10768 g) aux_sym_10448
  have : aux_sym_2733 (aux_sym_10768 g) (Fintype.card σ) 0 := ⟨pd.1.1⟩
  have : aux_sym_2733 (aux_sym_10768 g) (Fintype.card (σ ⊕ Fin s.N ⊕ aux_sym_3093 s ⊕ Fin s.N)) 8 := ⟨aux_sym_5 _ _ 8⟩
  have v := AuxNs34.aux_sym_353 (c := aux_sym_10768 g) (υ := (Sum.elim (C ∘ ρ) X : _ → MvPolynomial (Fin s.N ⊕ aux_sym_3093 s ⊕ Fin s.N) B))
  choose f f1 f2 using fun J i => (aux_lem_16287 (m := 1) (J := J) (φ := C) (n := X ∘ .inl) (y := X ∘ .inr ∘ .inl) aux_sym_10448 pd (fun i => v (.inl i))
    (fun j => v (.inr _)) (fun b => (v (.inr _)).up) i).toC
  choose e e1 e2 using fun Q : 𝒬 => (aux_lem_8256 (φ := C) (z := X ∘ .inr ∘ .inr) (y := X ∘ .inr ∘ .inl) aux_sym_10448 pd (fun i => v (.inl i))
    (fun j => v (.inr _)) (fun b => v (.inr _)) Q.2 (hQ _ Q.2)).toC
  refine ⟨fun J p => ∀ z, (∀ i, eval (Sum.elim p.1.1 (Sum.elim p.1.2 (Sum.elim p.2 z))) (f J i) = 0) ∧
    ∀ Q, eval (Sum.elim p.1.1 (Sum.elim p.1.2 (Sum.elim p.2 z))) (e Q) = 0, fun J => ?_, fun J ε n y => ?_⟩
  · have := AuxNs366.aux_lem_10622.aux_sym_10768 g
    have := fun i => aux_sym_360.aux_sym_1783 (s := aux_sym_10768 g) (f1 J i)
    have := fun Q => aux_sym_360.aux_sym_1783 (s := aux_sym_10768 g) (e1 Q)
    exact aux_sym_10488 (aux_sym_10768 g) 50
  have a (w : Fin s.N ⊕ aux_sym_3093 s ⊕ Fin s.N → ℂ) : (eval₂Hom ε w).comp C = ε ∧ eval₂Hom ε w ∘ X = w ∧
      Sum.elim (ε ∘ ρ) w = eval₂Hom ε w ∘ Sum.elim (C ∘ ρ) X :=
    ⟨RingHom.ext (eval₂Hom_C ε w), funext (eval₂Hom_X' ε w), funext fun t => by cases t <;> simp⟩
  simp only [(a _).2.2, ← f2, ← e2, of_ring_hom_lem_135, eq_of_ring_hom_lem_244, ← Function.comp_assoc, (a _).1, (a _).2.1]
  exact ⟨fun h z => ⟨congrFun h.1, fun Q => (congrArg (eval z) (sub_eq_zero.2 (h.2.2 Q Q.2))).trans (map_zero _)⟩,
    fun h => ⟨funext (h 0).1, (aux_sym_178 (funext (h 0).1)).1, fun Q q => sub_eq_zero.1 (MvPolynomial.funext fun z =>
      ((h z).2 ⟨Q, q⟩).trans (map_zero _).symm)⟩⟩
variable (aux_sym_407 : auxDef_9569) [IsDomain B] [CharZero B] [Algebra.FiniteType ℤ B] (hy : aux_sym_10496 P 𝒬 S)
include aux_sym_407 hy
theorem ring_hom_le_lem_3 : Ab (A 91 R) fun _ V => ∀ x : B →+* V, ∃ J, ∃ n : Fin s.N → ℕ, (∀ t, n t ≤ A 64 R) ∧ ∃ y, (∀ j, y j ∈ V) ∧
    aux_sym_9970 P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y := by
  obtain ⟨Φ, f1, f2⟩ := complex_iff_lem_59 g aux_sym_10448 hQ pd
  have := aux_decl_113 (c := aux_sym_10768 g) aux_sym_10448
  have : aux_sym_2733 (aux_sym_10768 g) (Fintype.card σ) 0 := ⟨pd.1.1⟩
  have f1 J := aux_sym_7622.aux_decl_157 (s := aux_sym_10768 g) (R := (aux_sym_10768 g).aux_sym_326 50) (f1 J)
  obtain ⟨M, M0, h⟩ := AuxNs334 hy (G := {n | ∀ t, n t ≤ A 64 R}) fun ε => by
    obtain ⟨J, b, aux_sym_3389, h⟩ := aux_decl_192 hy ε
    have := AuxNs366.aux_lem_10622.aux_sym_10768 g
    have := (f1 J).comp
    simp only [f2] at h ⊢
    exact ⟨J, aux_sym_7090 aux_sym_407 ((aux_sym_10768 g).aux_sym_8675 60) (aux_sym_5 _ _ 60) (aux_sym_5 _ _ 60) (S := fun p => ∃ y, Φ J (p, y)) (aux_sym_10488 (aux_sym_10768 g) 60) aux_sym_3389 h⟩
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : (σ → ℂ) → Prop, Z = fun ξ => ∃ x : B →+* ℂ, ξ = x ∘ ρ := ⟨_, rfl⟩
  have aux_sym_3308 : aux_sym_5796 (A 90 R) fun V (_ : Unit) => ∀ ξ, Z ξ → (∀ i, ξ i ∈ V) → ∃ J, ∃ n : Fin s.N → Fin ((aux_sym_10768 g).aux_sym_326 64 + 1), ∃ y, (∀ j, y j ∈ V) ∧
      Φ J ((ξ, fun t => (n t).1), y) := by
    have := AuxNs366.aux_lem_23891.aux_sym_10768 g
    have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 g) (aux_sym_5944 ▸ pd.1.2.2 : aux_sym_7604 R Z)).aux_sym_3836.comp
    have := fun J => (f1 J).aux_sym_3836.comp
    exact aux_sym_3308 (aux_sym_10768 g) 90
  subst aux_sym_5944
  intro p hp l V v x
  obtain ⟨J, n, y, u, w⟩ := AuxNs366.aux_decl_395 _ _ ((aux_sym_10768 g).aux_sym_8675 90) aux_sym_3308 (fun b => by
    obtain ⟨p, l, hp⟩ := Nat.exists_infinite_primes (b + M.natAbs + 1)
    have := (Ideal.span_singleton_prime (Int.natCast_ne_zero.2 hp.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp)
    obtain ⟨V, v⟩ := Z.AuxNs6209.aux_sym_195 (Int.castRingHom ℂ).injective_int (Ideal.span {(p : ℤ)})
    have v : V.valuation p < 1 := by simpa using (v p).2.2 (Ideal.mem_span_singleton_self _)
    refine ⟨p, hp, by omega, V, v, ?_⟩
    rintro _ ⟨x, rfl⟩ u
    obtain ⟨J, n, hn, y, u, w⟩ := h V (x.codRestrict V fun a => (Subring.closure_le (t := V.toSubring.comap x)).2
      (Set.range_subset_iff.2 u) (pd.1.2.1.ge trivial)) (of_prime_complex_lem hp v fun d => by
        have := Nat.le_of_dvd (Int.natAbs_pos.2 M0) (Int.natCast_dvd.1 d); omega)
    exact ⟨J, fun t => ⟨n t, Nat.lt_succ_of_le (hn t)⟩, y, u, (f2 ..).1 w⟩) p hp (((aux_sym_10768 g).up (j := 91)).trans_lt l) V v _ ⟨V.subtype.comp x, rfl⟩ fun i => (x _).2
  exact ⟨J, fun t => n t, fun t => Nat.le_of_lt_succ (n t).2, y, u, (f2 ..).2 w⟩
theorem aux_sym_216 (aux_sym_1524 : aux_sym_9078.F.auxDef_11238) (aux_sym_3994 : aux_sym_2206.aux_sym_10607 (algebraMap B (Localization.Away (R.factorial : B)) ∘ P.t)) {N p : ℕ} (aux_sym_3759 : 0 < N)
    (d : (A 91 R).factorial ∣ N) (hp : p.Prime) (u : ¬p ∣ N) (𝔪 : Ideal B) [𝔪.IsPrime] (h : (p : B) ∈ 𝔪) :
    ∃ (U : Type) (_ : CommRing U) (_ : IsDomain U) (ι : B →+* U) (g : aux_sym_5046 s.N U) (n : ℕ) (υ : Fin n → U) (q : Ideal U), aux_sym_3254 s U ∧
      IsUnit (N : U) ∧ ι.Etale ∧ AuxNs199 P 𝒬 ι g ∧ q.IsPrime ∧ q.comap ι = 𝔪 ∧ aux_sym_5771 (A 70 N) υ ∧ (∀ i, aux_sym_10005 (A 70 N) υ (ι (ρ i))) ∧
      ∀ b d a, (∀ j, d (ι (P.t j)) = if b = j then 1 else 0) → aux_sym_10149 P ι g d a → (∀ i, aux_sym_10005 (A 70 N) υ (d (υ i))) ∧ ∀ i, aux_sym_10005 (A 70 N) υ (a i) := by
  obtain ⟨t, ht⟩ := (aux_sym_1524 aux_sym_9078.F.aux_sym_4014 ((Algebraic.countable ℚ ℂ).mono fun x u => mem_algebraicClosure_iff.1 u)).2 s.m
  obtain ⟨ε, i⟩ := aux_sym_240 aux_sym_3994 R.factorial_ne_zero (ht.restrictScalars (RingHom.injective_int _))
  obtain ⟨V, v⟩ := Z.AuxNs6209.aux_sym_195 i 𝔪
  have vp : V.valuation p < 1 := map_natCast ε p ▸ (v p).2.2 h
  have l := (Nat.self_le_factorial _).trans (Nat.le_of_dvd aux_sym_3759 d)
  have l' := (aux_le_lem_2368 91 R).trans l
  have g' : aux_sym_6058 N := g.trans l'
  obtain ⟨J, n, hn, y, aux_sym_2778, y2⟩ := ring_hom_le_lem_3 g aux_sym_10448 hQ pd aux_sym_407 hy p hp (lt_of_not_ge fun o => u ((hp.dvd_factorial.2 o).trans d)) V vp
    (ε.codRestrict V fun a => (v a).1)
  obtain ⟨e, η, e1, e2, aux_sym_7858, aux_sym_755⟩ := comp (m := N) hy aux_sym_3994 ((Nat.factorial_dvd_factorial (aux_le_lem_2368 91 R)).trans d) _
    (Int.cast_natCast (R := V) N ▸ of_prime_complex_lem hp vp (mt Int.natCast_dvd_natCast.1 u)) aux_sym_2778 y2
  let κ := (Fintype.equivFin (σ ⊕ aux_sym_3093 s)).symm
  have aux_sym_874 := localization_alg_hom_lem_13 aux_sym_407 ((aux_sym_10768 g').aux_sym_8675 50) (aux_lem_17447 (J := J) g' l' aux_sym_10448 pd κ fun b => (hn b).trans (((aux_sym_10768 g).up (j := 91)).trans l)) e1
  have q := eq_zero_of_ring_hom_lem_4 (aux_eq_zero_lem_1429 P N J (.id B) (Nat.cast ∘ n)) (algebraMap _ (Localization.Away e))
  have w := det_lem_29 (aux_sym_178 q).2.2
  have : aux_sym_2733 (aux_sym_10768 g') R 0 := ⟨l'⟩
  have := aux_decl_113 (c := aux_sym_10768 g') aux_sym_10448
  have : aux_sym_2733 (aux_sym_10768 g') (Fintype.card σ) 0 := ⟨pd.1.1.trans l'⟩
  have : aux_sym_2733 (aux_sym_10768 g') (Fintype.card (Fin (Fintype.card (σ ⊕ aux_sym_3093 s)))) 8 := ⟨aux_sym_5 _ _ 8⟩
  have a (t) : AuxNs34 (aux_sym_10768 g') (algebraMap _ (Localization.Away e) ∘ Sum.elim (aux_sym_6936 P N J (.id B) (Nat.cast ∘ n) ∘ ρ)
      (aux_sym_6838 P N J (.id B) (Nat.cast ∘ n)) ∘ κ) (algebraMap _ _ (Sum.elim (aux_sym_6936 P N J (.id B) (Nat.cast ∘ n) ∘ ρ)
      (aux_sym_6838 P N J (.id B) (Nat.cast ∘ n)) t)) 8 := κ.apply_symm_apply t ▸ .aux_sym_353 _
  refine ⟨_, _, e2, _, _, _, _, (IsLocalRing.maximalIdeal V).comap η, w.2.1, w.1, aux_sym_2206.R.aux_sym_10632 (aux_lem_316 _ _ _ _ hy.ok)
    (RingHom.etale_algebraMap.2 (.of_isLocalizationAway e)), aux_sym_755, inferInstance, ?_, aux_sym_874, fun i => ((a (.inl i)).up (j := 69)).aux_sym_241,
    fun b d z o cn => ?_⟩
  · rw [Ideal.comap_comap, aux_sym_7858]
    exact Ideal.ext fun b => (V.valuation_lt_one_iff _).trans (v b).2
  obtain ⟨d1, d2, d3⟩ := aux_sym_2287 aux_sym_10448 pd (fun i => a (.inl i)) (fun j => a (.inr j)) q (fun b => by simp) o cn
  refine ⟨fun i => AuxNs34.aux_sym_241 (c := aux_sym_10768 g') (j := 69) ?_, fun i => ((d2 i).up (j := 69)).aux_sym_241⟩
  obtain ⟨i | j, rfl⟩ := κ.symm.surjective i <;> simp only [Function.comp_apply (g := κ), Function.comp_apply (x := κ.symm _), κ.apply_symm_apply]
  exacts [(d1 i).up, (d3 j).up]
omit g aux_sym_10448 hQ pd hy in
theorem aux_decl_659 (aux_sym_1524 : aux_sym_9078.F.auxDef_11238) {F : ℕ → ℕ} (aux_sym_8744 : AuxStruct114 F) : complexDef_115 (aux_sym_8270 F) := fun R σ B _ _ _ _ ρ g aux_sym_874 s l H μ 𝒬 P sh ok pd ex aux_sym_3994 N aux_sym_3759 d => by
  classical
  have : Algebra.FiniteType ℤ B := ⟨⟨Finset.univ.image ρ, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Algebra.adjoin_int, aux_sym_874.2.1]; rfl⟩⟩
  obtain ⟨S, s1, s2⟩ := sh.out
  have hy : aux_sym_10496 P 𝒬 S := ⟨ok, Ne.isUnit fun o => sh.aux_sym_8325.2.1.aux_sym_9261 ((map_eq_zero (Rat.castHom ℂ)).1
    ((aux_decl_539 _ _).trans (sh.aux_sym_8325.1 ▸ o))), ex,
    fun ε g gi => mvpoly_complex_eq_of_ring_hom_lem_3 P H 𝒬 sh.aux_sym_8325.1 sh.inv S s2 ε g gi (ex ε)⟩
  have d := (Nat.factorial_dvd_factorial (aux_sym_4136 aux_sym_8744 (j := 91) (n := 99) (by omega) R)).trans d
  have c := @aux_sym_216 _ _ _ _ _ _ _ _ _ _ g sh.sz.1 sh.sz.2.2.2.2 pd aux_sym_407 _ _ _ hy aux_sym_1524 aux_sym_3994 N
  refine ⟨fun p e hp u he k _ _ _ x hx => ?_, fun 𝔪 h u => ?_⟩
  · have := RingHom.ker_isPrime x
    obtain ⟨U, _, _, ι, G, -, -, q, un, -, aux_sym_4369, i, aux_sym_1323, aux_sym_1492, -⟩ := c aux_sym_3759 d hp u (RingHom.ker x)
      ((map_natCast x p).trans (CharP.cast_eq_zero k p))
    obtain ⟨y, rfl, -⟩ := aux_sym_2206.R.aux_sym_8060 aux_sym_4369 x aux_sym_1323 aux_sym_1492
    have l : A 91 R < p := lt_of_not_ge fun o => u ((hp.dvd_factorial.2 o).trans d)
    exact aux_sym_5789 hy hp he hx (of_mvpoly_ring_hom_lem_29 i y) ⟨map_ofNat y 2 ▸ un.1.map y, aux_decl_539 s.L y ▸ un.2.map y⟩
      (nz g sh.sz.1 sh.sz.2.2.2.2 s1 (((aux_sym_10768 g).up (i := 4) (j := 91)).trans_lt l) k)
      (sh.aux_sym_8325.1 ▸ sh.lang p e k hp ((aux_le_lem_2368 91 R).trans_lt l) he)
  let := Ideal.Quotient.field 𝔪
  obtain ⟨p, _⟩ := CharP.exists (B ⧸ 𝔪)
  obtain hp | rfl := CharP.char_is_prime_or_zero (B ⧸ 𝔪) p
  · have o : (p : B) ∈ 𝔪 := Ideal.Quotient.eq_zero_iff_mem.1 ((map_natCast _ p).trans (CharP.cast_eq_zero _ p))
    obtain ⟨U, _, _, ι, G, n, υ, q, -, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7, aux_sym_10581⟩ := c aux_sym_3759 d hp
      (fun v => u (𝔪.mem_of_dvd (Nat.cast_dvd_cast v) o)) 𝔪 o
    have l := aux_sym_4136 aux_sym_8744 (j := 70) (n := 99) (by omega) N
    have z {a : U} (h : aux_sym_10005 (A 70 N) υ a) : aux_sym_10005 (aux_sym_8270 F N) υ a := h.imp fun _ h =>
      ⟨⟨h.1.1.trans l, fun m => (h.1.2 m).trans (Int.ofNat_le.2 l)⟩, h.2⟩
    exact ⟨U, _, ‹_›, ι, G, n, υ, q, a1, a2, a3, aux_sym_6438, aux_sym_6135, ⟨aux_sym_1912.1.trans l, aux_sym_1912.2.1, aux_lem_13039 aux_sym_1912.2.2 l⟩, fun i => z (a7 i),
      fun b d a o cn => (aux_sym_10581 b d a o cn).imp (fun h i => z (h i)) fun h i => z (h i)⟩
  · have := CharP.charP_to_charZero (B ⧸ 𝔪)
    have : IsJacobsonRing ℤ := isJacobsonRing_iff_prime_eq.2 fun P h => by
      rcases eq_or_ne P ⊥ with rfl | o
      · refine eq_bot_iff.2 fun x u => ?_
        have := Int.isUnit_iff.1 (Ideal.mem_jacobson_bot.1 u x)
        exact show x = 0 by nlinarith [this.resolve_right (by nlinarith)]
      · have := h.isMaximal o
        exact Ideal.jacobson_eq_self_of_isMaximal
    have := finite_of_finite_type_of_isJacobsonRing ℤ (B ⧸ 𝔪)
    exact absurd (isField_of_isIntegral_of_isField (algebraMap ℤ (B ⧸ 𝔪)).injective_int (Field.toIsField _)) Int.not_isField

end aux_sym_4729.C.aux_sym_9112
