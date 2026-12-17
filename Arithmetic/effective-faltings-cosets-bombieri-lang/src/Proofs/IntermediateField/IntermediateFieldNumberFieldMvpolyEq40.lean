module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace35
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq21
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs6300
open NumberField MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs4389

theorem aeval_of_mvpoly_lem_96 {k R : Type} [CommRing k] [CommRing R] [Algebra k R] {r : ℕ} (θ : k)
    (p : MvPolynomial (Option (Fin (r + 1))) ℤ) (u : Fin (r + 1) → R) :
    aeval u (aux_sym_9076 θ p) = aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k R θ) u) p := by
  induction p using MvPolynomial.induction_on with
  | C m => simp [aux_sym_9076]
  | add p p' hp hp' => simp only [aux_sym_9076, map_add] at hp hp' ⊢; rw [hp, hp']
  | mul_X p v hp =>
    simp only [aux_sym_9076, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

theorem aeval_eq_of_mvpoly_lem_137 {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F) {n : Type} (u : n → K)
    (hu : ∀ l, u l ∈ z.A) (p : MvPolynomial n ℤ) :
    aeval u p ∈ z.A ∧ z.val (aeval u p) = aeval (fun l => z.val (u l)) p := by
  induction p using MvPolynomial.induction_on with
  | C m =>
    have hm : ((m : ℤ) : K) ∈ z.A := intCast_mem z.A m
    have e1 : aeval u (C m : MvPolynomial n ℤ) = (m : K) := by simp
    have e2 : aeval (fun l => z.val (u l)) (C m : MvPolynomial n ℤ) = (m : F) := by simp
    rw [e1, e2]
    refine ⟨hm, ?_⟩
    simp only [aux_sym_5167.V.AuxStruct13.val, dif_pos hm]
    have : (⟨(m : K), hm⟩ : z.A) = (m : z.A) := Subtype.ext (by simp)
    rw [this, map_intCast]
  | add p p' hp hp' =>
    refine ⟨by rw [map_add]; exact z.A.add_mem hp.1 hp'.1, ?_⟩
    rw [map_add, map_add, AuxNs3691.aux_lem_530 z hp.1 hp'.1, hp.2, hp'.2]
  | mul_X p l hp =>
    refine ⟨by rw [map_mul, aeval_X]; exact z.A.mul_mem hp.1 (hu l), ?_⟩
    rw [map_mul, map_mul, aeval_X, aeval_X, AuxNs3691.aux_lem_585 z hp.1 (hu l), hp.2]

theorem alg_hom_option_eq_of_intermediate_field_lem {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K] {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {r : ℕ} {ξ : Fin (r + 1) → K}
    (hξ : IntermediateField.adjoin k (Set.range ξ) = ⊤) :
    gen (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k K θ) ξ) = ⊤ := by
  set S := gen (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k K θ) ξ) with hS
  have h_step_33878 : algebraMap k K θ ∈ S := IntermediateField.subset_adjoin ℚ _ ⟨none, rfl⟩
  have h_step_7438 : ∀ l, ξ l ∈ S := fun l => IntermediateField.subset_adjoin ℚ _ ⟨some l, rfl⟩
  have hk : ∀ c : k, algebraMap k K c ∈ S := by
    intro c
    have hc : c ∈ IntermediateField.adjoin ℚ {θ} := by rw [hθ]; exact IntermediateField.mem_top
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact h_step_33878
    | algebraMap x =>
      rw [← IsScalarTower.algebraMap_apply]
      exact S.algebraMap_mem x
    | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact S.mul_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact S.inv_mem hx
  let aux_sym_6650 : IntermediateField k K :=
    { S.toSubfield with algebraMap_mem' := hk }
  have hle : IntermediateField.adjoin k (Set.range ξ) ≤ aux_sym_6650 :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨l, rfl⟩; exact h_step_7438 l)
  rw [hξ] at hle
  refine eq_top_iff.2 fun x _ => ?_
  exact hle (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField k K))

variable {k : Type} [Field k] {r : ℕ} {h_step_17734 : Type} {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k}

theorem aux_lem_593 [CharZero k] {G : ℕ → ℕ} (h_step_5478 : mvpolyAevalDef_94 G) {θ : k} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    {K : Type} [Field K] [CharZero K] [Algebra k K] {ξ : Fin (r + 1) → K}
    (hξ : IntermediateField.adjoin k (Set.range ξ) = ⊤) {τ : Type} [Fintype τ] (y : τ → K)
    (hy : AlgebraicIndependent ℚ y) (n : ℕ) (hcard : Fintype.card τ ≤ n) (hr : r + 2 ≤ n)
    (h_step_33977 : aux_sym_9536 n y (algebraMap k K θ)) (h_step_15142 : ∀ l, aux_sym_9536 n y (ξ l)) :
    ∃ h : MvPolynomial (Option (Fin (r + 1))) ℤ, aux_sym_388 (G n) h ∧
      aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k K θ) ξ) h ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (x : Fin (r + 1) → F),
        (∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval x p = 0) →
        aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k F θ) x) h ≠ 0 →
        ∃ aux_sym_9791 : aux_sym_5167.V.AuxStruct13 K F, auxDef_6647 n y aux_sym_9791 ∧ aux_sym_9791.val (algebraMap k K θ) = algebraMap k F θ ∧
          ∀ l, aux_sym_9791.val (ξ l) = x l := by
  classical
  let E : AuxNs1828 := ⟨K, τ, y, hy⟩
  let w : Option (Fin (r + 1)) → K := fun v => v.elim (algebraMap k K θ) ξ
  have aux_sym_10797 : E.AuxStruct302 n w := by
    refine ⟨hcard, by simp [hr], fun v => ?_⟩
    cases v with
    | none => exact h_step_33977
    | some l => exact h_step_15142 l
  obtain ⟨h, hh, hw0, aux_sym_2202⟩ := h_step_5478 E n (Option (Fin (r + 1))) w aux_sym_10797 (alg_hom_option_eq_of_intermediate_field_lem hθ hξ)
  refine ⟨h, hh, hw0, fun F _ _ x hspec hx => ?_⟩
  have aux_sym_2720 : AuxNs3351 w (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k F θ) x) := by
    intro f hf
    rw [← aeval_of_mvpoly_lem_96] at hf ⊢
    exact hspec _ hf
  obtain ⟨aux_sym_9791, hD, aux_sym_6589⟩ := aux_sym_2202 F _ aux_sym_2720 hx
  exact ⟨aux_sym_9791, hD, aux_sym_6589 none, fun l => aux_sym_6589 (some l)⟩

section sizes
open MvPolynomial

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P 0).1 hg hP

theorem aux_lem_8754 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) :
    aux_sym_388 (g + g') (P * Q) :=
  (aux_lem_31905 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem mvpoly_lem_226 {σ : Type} (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ 1 1 0 0).2.2.1 i

theorem aux_sym_10705 {τ R : Type} [CommRing R] {y : τ → R} {x : R} {g g' : ℕ} (hg : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, aux_sym_6714 hg hb, he⟩

theorem of_mvpoly_lem_241 {k : Type} [Field k] {r : ℕ} {g : ℕ} {θ : k} {p : MvPolynomial (Fin (r + 1)) k}
    (hp : AuxNs302 g θ p) : mvpolyAevalDef_56 g (fun _ : Unit => θ) p := by
  obtain ⟨q, hq, rfl⟩ := hp
  refine ⟨rename (fun v : Option (Fin (r + 1)) => v.elim (Sum.inl ()) Sum.inr) q,
    (aux_lem_31905 _ _ g g q 0).2.2.2.2.2.2.2.2.2.1 hq _, ?_⟩
  rw [aeval_rename]
  unfold aux_sym_9076
  exact congrArg (fun f => aeval f q) (funext fun v => by cases v <;> rfl)

theorem of_mvpoly_lem_288 {γ k : Type} [Field k] {r : ℕ} {g g' : ℕ} {c : γ → k} {p : MvPolynomial (Fin (r + 1)) k}
    (hg : g ≤ g') (hp : mvpolyAevalDef_56 g c p) : mvpolyAevalDef_56 g' c p := by
  obtain ⟨q, hq, he⟩ := hp
  exact ⟨q, aux_sym_6714 hg hq, he⟩

theorem aux_lem_24726 {γ k : Type} [Fintype γ] [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.AuxNs1344 o ξ} {g g' : ℕ} {c : γ → k} {U : Finset γ}
    {T : Finset (Fin (r + 1))} (hΦ : Φ.AuxNs3915 g c U T) (hg : g ≤ g') : Φ.AuxNs3915 g' c U T := by
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7⟩ := hΦ
  refine ⟨h1, h2.trans hg, fun a b l => ?_, h4, h5, fun j => aux_sym_10705 hg (aux_sym_10106 j), fun l =>
    ⟨aux_sym_10705 hg (h7 l).1, fun i => aux_sym_10705 hg ((h7 l).2 i)⟩⟩
  obtain ⟨q, hq, he⟩ := h3 a b l
  exact ⟨q, aux_sym_6714 hg hq, he⟩

theorem aux_sym_7476 {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} [Fintype ι]
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ} {g g' : ℕ} {θ : k} (h : AuxNs4373 g θ ρ ω)
    (hg : g ≤ g') : AuxNs4373 g' θ ρ ω := by
  obtain ⟨h1, ⟨μ, hμ, h_step_34433, h_step_41775⟩, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩ := h
  refine ⟨h1, ⟨μ, hμ, aux_sym_6714 hg h_step_34433, h_step_41775⟩, h3.trans hg, h4.trans hg, h5.trans hg, aux_sym_10106.trans hg,
    fun i => ?_, fun a b l => ?_⟩
  · obtain ⟨q, hq, he⟩ := h7 i
    exact ⟨q, aux_sym_6714 hg hq, he⟩
  · obtain ⟨q, hq, he⟩ := h_step_21241 a b l
    exact ⟨q, aux_sym_6714 hg hq, he⟩

theorem alg_hom_of_mvpoly_aeval_lem {k K τ : Type} [Field k] [Field K] [Algebra k K] {θ : k} {g : ℕ}
    (hμ : ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ aux_sym_388 g μ ∧ aeval (fun _ => θ) μ = 0) (y : τ → K) :
    aux_sym_9536 g y (algebraMap k K θ) := by
  obtain ⟨μ, hμ, hb, he⟩ := hμ
  refine ⟨rename (fun _ : Unit => (none : Option τ)) μ, ?_, (aux_lem_31905 _ _ g g μ 0).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
  · exact fun h0 => hμ (rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h0, map_zero]))
  · rw [aeval_rename]
    have : ((fun o : Option τ => o.elim (algebraMap k K θ) y) ∘ fun _ : Unit => (none : Option τ)) =
        fun _ => algebraMap k K θ := rfl
    rw [this]
    have h2 := congrArg (algebraMap k K) he
    rw [map_zero, ← aeval_algebraMap_apply] at h2
    exact h2

theorem aeval_eq_of_mvpoly_alg_hom_lem_13 {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
    (z : aux_sym_5167.V.AuxStruct13 K F) {θ : k} (hθ : algebraMap k K θ ∈ z.A) (h_step_11845 : z.val (algebraMap k K θ) = algebraMap k F θ)
    {r : ℕ} (u : Fin (r + 1) → K) (hu : ∀ l, u l ∈ z.A) (p : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval u (aux_sym_9076 θ p) ∈ z.A ∧ z.val (aeval u (aux_sym_9076 θ p)) = aeval (fun l => z.val (u l)) (aux_sym_9076 θ p) := by
  rw [aeval_of_mvpoly_lem_96, aeval_of_mvpoly_lem_96]
  obtain ⟨h1, h2⟩ := aeval_eq_of_mvpoly_lem_137 z (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k K θ) u)
    (fun v => by cases v with | none => exact hθ | some l => exact hu l) p
  refine ⟨h1, ?_⟩
  rw [h2]
  refine congrArg (fun f => aeval f p) (funext fun v => ?_)
  cases v with
  | none => exact h_step_11845
  | some l => rfl

theorem mvpoly_le_lem_112 {k : Type} [Field k] {r : ℕ} (θ : k)
    (p : MvPolynomial (Option (Fin (r + 1))) ℤ) : (aux_sym_9076 θ p).totalDegree ≤ p.totalDegree := by
  classical
  unfold aux_sym_9076
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun i => d i) fun i _ => (totalDegree_pow _ _).trans ?_) (le_totalDegree hd)
  have h1 : (Option.elim i (C θ) X : MvPolynomial (Fin (r + 1)) k).totalDegree ≤ 1 := by
    cases i with
    | none => simp
    | some l => exact (totalDegree_X l).le
  calc d i * _ ≤ d i * 1 := Nat.mul_le_mul_left _ h1
    _ = d i := mul_one _

end sizes

end AuxNs3019.AuxNs3294.AuxNs6300
