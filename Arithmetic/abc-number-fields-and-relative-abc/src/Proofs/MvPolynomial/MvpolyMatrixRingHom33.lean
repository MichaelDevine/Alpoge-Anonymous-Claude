import Proofs.MvPolynomial.MvpolyMatrixDet183
import Proofs.MvPolynomial.MvpolyPolyMatrix156

section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs3435
open Fintype (card)

namespace AuxNs2748

variable {τ Ψ : Type}

def split (P : MvPolynomial (τ ⊕ Ψ) ℤ) : MvPolynomial Ψ (MvPolynomial τ ℤ) :=
  sumAlgEquiv ℤ Ψ τ (rename Sum.swap P)

def aux_decl_544 [Fintype Ψ] (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ β ∈ (split P).support, (split P).coeff β * ∏ f, num f ^ β f * den f ^ (g - β f)

theorem mvpoly_alg_hom_eq_lem_33 {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q (split P) = aeval (Sum.elim w q) P := by
  have key : (eval₂Hom (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q).comp
      ((sumAlgEquiv ℤ Ψ τ).toRingHom.comp (rename Sum.swap).toRingHom) =
      (aeval (Sum.elim w q) : MvPolynomial (τ ⊕ Ψ) ℤ →ₐ[ℤ] K).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) ?_
    · simp
    · rintro (t | f) <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  exact RingHom.congr_fun key P

theorem aux_lem_33159 {P : MvPolynomial (τ ⊕ Ψ) ℤ} {β : Ψ →₀ ℕ} (hβ : β ∈ (split P).support) (f : Ψ) :
    β f ≤ P.totalDegree := by
  obtain ⟨γ, hγ⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hβ)
  rw [split, coeff_eq_of_mvpoly_lem_63] at hγ
  have h := mvpoly_le_lem_232 _ (mem_support_iff.mpr hγ) (Sum.inl f)
  simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h
  exact h.trans (totalDegree_rename_le _ _)

theorem coeff_sum_le_of_mvpoly_lem_19 (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    ∑ β ∈ (split P).support, mvpolyCoeffSumDef_18 ((split P).coeff β) ≤ mvpolyCoeffSumDef_18 P := by
  classical
  set R := rename Sum.swap P
  have hinj : Set.InjOn (fun x : (_ : Ψ →₀ ℕ) × (τ →₀ ℕ) => Finsupp.sumElim x.1 x.2)
      ((split P).support.sigma fun β => ((split P).coeff β).support) := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    have h1 : a = a' := by ext i; simpa using DFunLike.congr_fun h (Sum.inl i)
    have h2 : b = b' := by ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
    subst h1 h2
    rfl
  refine le_trans ?_ (le_of_mvpoly_lem_15 Sum.swap P)
  unfold mvpolyCoeffSumDef_18
  rw [Finset.sum_sigma']
  calc _ = ∑ x ∈ (split P).support.sigma (fun β => ((split P).coeff β).support),
        (R.coeff (Finsupp.sumElim x.1 x.2)).natAbs :=
        Finset.sum_congr rfl fun x _ => by rw [split, coeff_eq_of_mvpoly_lem_63]
    _ = ∑ y ∈ ((split P).support.sigma (fun β => ((split P).coeff β).support)).image
        (fun x => Finsupp.sumElim x.1 x.2), (R.coeff y).natAbs :=
            (Finset.sum_image (f := fun y => (R.coeff y).natAbs) hinj).symm
    _ ≤ ∑ y ∈ R.support, (R.coeff y).natAbs := by
        refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun x hx => ?_)
        rw [Finset.mem_sigma] at hx
        have h := mem_support_iff.mp hx.2
        rw [split, coeff_eq_of_mvpoly_lem_63] at h
        exact mem_support_iff.mpr h

theorem card_of_mvpoly_lem_4 [Fintype Ψ] {g e : ℕ} {num den : Ψ → MvPolynomial τ ℤ}
    (hnd : ∀ f, aux_sym_388 e (num f) ∧ aux_sym_388 e (den f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : aux_sym_388 g P) :
    aux_sym_388 (g + card Ψ * (g * e)) (aux_decl_544 g num den P) := by
  have h_step_12338 : ∀ β ∈ (split P).support,
      aux_sym_388 (card Ψ * (g * e)) (∏ f, num f ^ β f * den f ^ (g - β f)) := by
    intro β hβ
    have h := prod_of_mvpoly_lem_2 Finset.univ (fun f => num f ^ β f * den f ^ (g - β f))
        (g := g * e) fun f _ => by
      have hb := aux_lem_8754 (aux_lem_9332 (hnd f).1 (β f)) (aux_lem_9332 (hnd f).2 (g - β f))
      rwa [← add_mul, Nat.add_sub_cancel' ((aux_lem_33159 hβ f).trans hP.1)] at hb
    simpa [Finset.card_univ] using h
  have hcoeff : ∀ β, aux_sym_388 g ((split P).coeff β) := fun β =>
    coeff_of_mvpoly_lem_27 (aux_sym_10023 hP Sum.swap) β
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hcoeff β).1 (h_step_12338 β hβ).1)
  · change mvpolyCoeffSumDef_18 _ ≤ _
    calc mvpolyCoeffSumDef_18 (aux_decl_544 g num den P)
        ≤ ∑ β ∈ (split P).support, mvpolyCoeffSumDef_18 ((split P).coeff β) * 2 ^ (card Ψ * (g * e)) :=
          (sum_le_of_mvpoly_finset_lem_16 _ _).trans (Finset.sum_le_sum fun β hβ =>
            (le_of_mvpoly_lem_131 _ _).trans (Nat.mul_le_mul_left _ (h_step_12338 β hβ).2))
      _ ≤ mvpolyCoeffSumDef_18 P * 2 ^ (card Ψ * (g * e)) := by
          rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (coeff_sum_le_of_mvpoly_lem_19 P)
      _ ≤ 2 ^ g * 2 ^ (card Ψ * (g * e)) := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + card Ψ * (g * e)) := (pow_add _ _ _).symm

theorem aeval_of_mvpoly_lem_10 [Fintype Ψ] {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) {g : ℕ}
    {num den : Ψ → MvPolynomial τ ℤ}
    (hq : ∀ f, aeval w (den f) * q f = aeval w (num f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : P.totalDegree ≤ g) :
    aeval w (aux_decl_544 g num den P) = (∏ f, aeval w (den f)) ^ g * aeval (Sum.elim w q) P := by
  rw [← mvpoly_alg_hom_eq_lem_33, eval₂_eq', aux_decl_544, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [map_mul, map_prod, ← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  congr 1
  refine Finset.prod_congr rfl fun f _ => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ((aux_lem_33159 hβ f).trans hP)
  rw [map_mul, map_pow, map_pow, ← hq f, hm, Nat.add_sub_cancel_left]
  ring

end AuxNs2748

open AuxNs2748 in
theorem aux_lem_32669 : AuxNs2748 := by
  intro _ g e τ Ψ K _ _ w q P Q hq hP hQ h_step_17208
  choose num den hnum hden aux_sym_8036 hrel using hq
  have hnd : ∀ f, aux_sym_388 e (num f) ∧ aux_sym_388 e (den f) := fun f => ⟨hnum f, hden f⟩
  have hsize : g + card Ψ * (g * e) ≤ 2 * (g + 1) * (card Ψ * e + 1) := by
    nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le g]
  have hD : (∏ f, aeval w (den f)) ^ g ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun f _ => aux_sym_8036 f)
  refine ⟨aux_decl_544 g num den P, aux_decl_544 g num den Q, aux_sym_6714 hsize (card_of_mvpoly_lem_4 hnd hP),
    aux_sym_6714 hsize (card_of_mvpoly_lem_4 hnd hQ), ?_, ?_⟩
  · rw [aeval_of_mvpoly_lem_10 w q hrel hQ.1]
    exact mul_ne_zero hD h_step_17208
  · rw [aeval_of_mvpoly_lem_10 w q hrel hQ.1, aeval_of_mvpoly_lem_10 w q hrel hP.1]
    field_simp

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs3435
open Fintype (card)

namespace AuxNs5663

variable {τ Ψ : Type} [Fintype Ψ]

def aux_decl_544 (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (h : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ a ∈ h.support, C (h.coeff a) * (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1 1 *
    ∏ f, num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f)))

theorem prod_lem_72 {R : Type} [CommRing R] (a : τ ⊕ Ψ →₀ ℕ) (x : τ ⊕ Ψ → R) :
    ∏ i ∈ a.support, x i ^ a i =
      ((Finsupp.sumFinsuppEquivProdFinsupp a).1.prod fun i k => x (Sum.inl i) ^ k) *
        ∏ f, x (Sum.inr f) ^ a (Sum.inr f) := by
  change a.prod (fun i k => x i ^ k) = _
  obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
  rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.prod_sumElim]
  simp only [Function.comp_def, Finsupp.sumElim_inr]
  rw [Finsupp.prod_fintype p.2 _ fun _ => pow_zero _]

theorem aeval_of_mvpoly_lem_10 {R : Type} [CommRing R] {g : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g) (u : τ → R) (z : Ψ → R)
    (hz : ∀ f, aeval u (den f) * z f = aeval u (num f)) :
    aeval u (aux_decl_544 g num den h) = (∏ f, aeval u (den f)) ^ g * aeval (Sum.elim u z) h := by
  classical
  conv_rhs => rw [h.as_sum]
  rw [aux_decl_544, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : ∀ f, a (Sum.inr f) ≤ g := fun f => (mvpoly_le_lem_232 h ha _).trans hg
  have hf : ∀ f, aeval u (num f) ^ a (Sum.inr f) * aeval u (den f) ^ (g - a (Sum.inr f)) =
      z f ^ a (Sum.inr f) * aeval u (den f) ^ g := fun f => by
    rw [← hz, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (hle f), mul_comm]
  simp only [map_mul, map_prod, map_pow, aeval_C, aeval_monomial, map_one, one_mul, hf]
  change _ = _ * (_ * ∏ i ∈ a.support, Sum.elim u z i ^ a i)
  rw [prod_lem_72, Finset.prod_mul_distrib, Finset.prod_pow]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

omit [Fintype Ψ] in
theorem finsupp_of_mvpoly_lem_2 {g : ℕ} {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g)
    {a : τ ⊕ Ψ →₀ ℕ}
    (ha : a ∈ h.support) : aux_sym_388 g (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1
        (1 : ℤ)) := by
  refine ⟨?_, ?_⟩
  · rw [totalDegree_monomial _ one_ne_zero]
    refine le_trans ?_ ((le_totalDegree ha).trans hg)
    obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
    rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.sum_sumElim]
    exact Nat.le_add_right _ _
  · change mvpolyCoeffSumDef_18 _ ≤ _
    rw [aux_lem_10125]
    simpa using Nat.one_le_two_pow

theorem of_mvpoly_lem_29 {g e k : ℕ} {num den : MvPolynomial τ ℤ} (hn : aux_sym_388 e num)
    (hd : aux_sym_388 e den)
    (hk : k ≤ g) : aux_sym_388 (g * e) (num ^ k * den ^ (g - k)) := by
  have := aux_lem_8754 (aux_lem_9332 hn k) (aux_lem_9332 hd (g - k))
  rwa [← add_mul, Nat.add_sub_cancel' hk] at this

theorem sum_mem_of_mvpoly_finset_lem_9 {ι σ : Type} {g G : ℕ} (s : Finset ι) (c : ι → ℤ)
    (T : ι → MvPolynomial σ ℤ)
    (hc : ∑ a ∈ s, (c a).natAbs ≤ 2 ^ g) (hT : ∀ a ∈ s, aux_sym_388 G (T a)) :
    aux_sym_388 (g + G) (∑ a ∈ s, C (c a) * T a) := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hT a ha).1.trans (Nat.le_add_left _ _)
  · change mvpolyCoeffSumDef_18 _ ≤ _
    have h_step_12338 : ∀ a ∈ s, mvpolyCoeffSumDef_18 (C (c a) * T a) ≤ (c a).natAbs * 2 ^ G := fun a ha => by
      refine (le_of_mvpoly_lem_131 _ _).trans ?_
      rw [C_apply, aux_lem_10125]
      exact Nat.mul_le_mul_left _ (hT a ha).2
    calc mvpolyCoeffSumDef_18 (∑ a ∈ s, C (c a) * T a) ≤ ∑ a ∈ s, (c a).natAbs * 2 ^ G :=
          (sum_le_of_mvpoly_finset_lem_16 _ _).trans (Finset.sum_le_sum h_step_12338)
      _ = (∑ a ∈ s, (c a).natAbs) * 2 ^ G := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ g * 2 ^ G := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (g + G) := (pow_add _ _ _).symm

theorem card_of_mvpoly_lem_4 {g e : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    (hnd : ∀ f, aux_sym_388 e (num f) ∧ aux_sym_388 e (den f)) {h : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hh : aux_sym_388 g h) :
    aux_sym_388 (g + (g + card Ψ * (g * e))) (aux_decl_544 g num den h) := by
  refine sum_mem_of_mvpoly_finset_lem_9 h.support (fun a => h.coeff a) _ hh.2 fun a ha =>
    aux_lem_8754 (finsupp_of_mvpoly_lem_2 hh.1 ha) ?_
  have := prod_of_mvpoly_lem_2 (Finset.univ : Finset Ψ)
    (fun f => num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f))) fun f _ =>
      of_mvpoly_lem_29 (hnd f).1 (hnd f).2 ((mvpoly_le_lem_232 h ha _).trans hh.1)
  rwa [Finset.card_univ] at this

end AuxNs5663

theorem aux_lem_15301 : AuxNs5663 := by
  intro _ g e τ Ψ K S _ _ _ y w num den q q' hnd hy hw h_step_33593 h hh h0
  have hK := AuxNs5663.aeval_of_mvpoly_lem_10 num den hh.1 y q fun f => (hy f).2
  have hS := AuxNs5663.aeval_of_mvpoly_lem_10 num den hh.1 w q' fun f => (hw f).2
  have hB : aux_sym_388 (2 * (g + 1) * (card Ψ * e + 1)) (AuxNs5663.aux_decl_544 g num den h) :=
    aux_sym_6714 (by nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le (card Ψ * g * e)])
      (AuxNs5663.card_of_mvpoly_lem_4 num den hnd hh)
  have h1 := h_step_33593 _ hB (by rw [hK, h0, mul_zero])
  rw [hS] at h1
  exact ((IsUnit.prod_iff.mpr fun f _ => (hw f).1).pow g).mul_right_eq_zero.mp h1

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
open aux_sym_5167.One

namespace AuxNs4422
variable {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')

theorem aux_lem_25841 {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin (n + 1)) :
    lead (M.map f) τ i = f (lead M τ i) := by
  unfold lead
  rw [RingHom.map_det]
  rfl

theorem aux_eq_lem_4395 {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin n) (l : ι) :
    aux_sym_14 (M.map f) τ i l = f (aux_sym_14 M τ i l) :=
  aux_lem_25841 f M _ _

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : AuxStruct121 σ s s' r)
  (z : AuxNs4590 (σ ⊕ Fin r) s s' r' S)

omit [Fintype σ] in
theorem aux_lem_21654 : κ.aux_sym_4531 (z.map f) = (κ.aux_sym_4531 z).map f := by
  ext l c
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
    simp only [AuxStruct121.aux_sym_4531, AuxNs4590.map, Matrix.map_apply, Fin.append_left, Fin.append_right] <;>
    split_ifs <;> simp

omit [Fintype σ] in
theorem aux_eq_lem_9997 (i : Fin (s + r + 1)) : κ.auxDef_116 (z.map f) i = f (κ.auxDef_116 z i) := by
  unfold AuxStruct121.auxDef_116
  rw [aux_lem_21654, aux_lem_25841]

omit [Fintype σ] [DecidableEq σ] in
theorem aux_eq_lem_9280 : κ.aux_sym_363 (z.map f) = f (κ.aux_sym_363 z) := by
  unfold AuxStruct121.aux_sym_363
  rw [RingHom.map_det]
  rfl

omit [Fintype σ] [DecidableEq σ] in
theorem aux_sym_1708 (l : σ ⊕ Fin r) : (z.map f).x l = f (z.x l) := rfl

omit [Fintype σ] [DecidableEq σ] in
theorem matrix_lem_29 (a : Fin r') : (Matrix.of fun l' =>
    Fin.snoc (α := fun _ => S') ((z.map f).A l') ((z.map f).ν l' a)) =
    (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a)).map f := by
  ext l c
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [AuxNs4590.map]

end AuxNs4422

open AuxNs4422 in
theorem aux_lem_11414 : AuxNs4422 := by
  intro σ _ _ s s' r r' D W l' κ S S' _ _ f z
  refine ⟨aux_eq_lem_9997 f κ z, aux_eq_lem_9280 f κ z, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨(_ | l), (a | j)⟩) | (_ | j)) <;>
      simp [AuxStruct121.aux_sym_201, aux_sym_1708, aux_eq_lem_9997, aux_eq_lem_9280, aux_lem_21654, aux_eq_lem_4395, matrix_lem_29, aux_lem_25841,
          apply_ite f, map_ofNat]
  · simp [AuxStruct121.aux_sym_5421, aux_sym_1708, aux_eq_lem_9997, map_prod]

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207

end

end

namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
open aux_sym_5167.One
open Fintype (card)

namespace AuxNs1189

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r : ℕ}

def aux_decl_109 (κ : AuxStruct121 σ s s' r) :
    Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r) :=
  (κ.kind, κ.real, κ.e, κ.i₀, κ.τ, κ.B)

omit [Fintype σ] [DecidableEq σ] in
theorem aux_injective_lem_226 : Function.Injective (aux_decl_109 : AuxStruct121 σ s s' r → _) := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
  simp only [aux_decl_109, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

def finsetDef_202 (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ) :
    Finset (Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r)) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.Icc (-(W : ℤ)) W) ×ˢ
    Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ

theorem aux_mem_lem_2623 {W : ℕ} {κ : AuxStruct121 σ s s' r} (h : κ.auxDef_3529 W) :
    aux_decl_109 κ ∈ finsetDef_202 σ s s' r W := by
  simp only [finsetDef_202, aux_decl_109, Finset.mem_product, Finset.mem_univ, Fintype.mem_piFinset,
      Finset.mem_Icc, true_and,
    and_true]
  intro l
  have := h.1 l
  omega

theorem card_le_lem_68 : card (Fin (s + r) ≃ σ ⊕ Fin r) ≤ (card σ + r).factorial := by
  rcases isEmpty_or_nonempty (Fin (s + r) ≃ σ ⊕ Fin r) with _ | ⟨⟨τ⟩⟩
  · simp
  · rw [Fintype.card_equiv τ, Fintype.card_congr τ, Fintype.card_sum, Fintype.card_fin]

theorem card_le_lem_232 (W : ℕ) : (finsetDef_202 σ s s' r W).card ≤ auxDef_6097 (card σ + r) s' W := by
  set N := card σ + r
  have hN : card (σ ⊕ Fin r) = N := by simp [N]
  have h_step_32804 : (Finset.Icc (-(W : ℤ)) W).card = 2 * W + 1 := by
    rw [Int.card_Icc]; omega
  have hpi : (Fintype.piFinset fun _ : σ ⊕ Fin r => Finset.Icc (-(W : ℤ)) W).card =
      (2 * W + 1) ^ N := by
    rw [Fintype.card_piFinset, h_step_32804, Finset.prod_const, Finset.card_univ, hN]
  simp only [finsetDef_202, Finset.card_product, Finset.card_univ, hpi, Fintype.card_fin,
      Fintype.card_bool,
    Fintype.card_fun, hN]
  have hf : N.factorial ≤ (N + 1) ^ N :=
    (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
  have hs : N ^ s' ≤ (N + 1) ^ s' := Nat.pow_le_pow_left (Nat.le_succ N) s'
  have he := card_le_lem_68 (σ := σ) (s := s) (r := r)
  have key : N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) ^ (N + s' + 1) := by
    calc N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) * (N + 1) ^ N * (N + 1) ^ s' := by
          gcongr
          · exact Nat.le_succ N
          · exact he.trans hf
      _ = (N + 1) ^ (N + s' + 1) := by ring
  unfold auxDef_6097
  calc 3 * (2 * ((2 * W + 1) ^ N * (N * (card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s'))))
      = 6 * (2 * W + 1) ^ N * (N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s') := by ring
    _ ≤ 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) := by gcongr

end AuxNs1189

open AuxNs1189 in
theorem aux_lem_2955 : AuxNs1189 := by
  intro σ _ _ s s' r W
  have hsub : aux_decl_109 '' {κ : AuxStruct121 σ s s' r | κ.auxDef_3529 W} ⊆ ↑(finsetDef_202 σ s s' r W) := by
    rintro _ ⟨κ, hκ, rfl⟩
    exact aux_mem_lem_2623 hκ
  have hinj : Set.InjOn aux_decl_109 {κ : AuxStruct121 σ s s' r | κ.auxDef_3529 W} := aux_injective_lem_226.injOn
  refine ⟨Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj, ?_⟩
  rw [← hinj.ncard_image]
  calc (aux_decl_109 '' {κ : AuxStruct121 σ s s' r | κ.auxDef_3529 W}).ncard ≤
        (↑(finsetDef_202 σ s s' r W) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (finsetDef_202 σ s s' r W).card := Set.ncard_coe_finset _
    _ ≤ auxDef_6097 (card σ + r) s' W := card_le_lem_232 W

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
