import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe5
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly33
import Proofs.NumberField.NumberFieldMvpolyMatrixEq11
set_option autoImplicit false

namespace AuxNs6005.P
end AuxNs6005.P
namespace AuxNs3345.P
open AuxNs6005 AuxNs6005.P
variable [AuxNs51]
open MvPolynomial aux_sym_10583 AuxNs AuxNs5267 AuxNs3482 aux_sym_5167.V.aux_sym_7037 Sum
open Fintype (card)
noncomputable section
namespace AuxNs1258
variable {σ K Λ A B : Type} {g : ℕ}
theorem aux_decl_338 [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B) (t : σ → A) (H : MvPolynomial σ ℤ) :
    φ (aeval t H) = aeval (fun i => φ (t i)) H := by
  rw [map_aeval, aeval_eq_eval₂Hom]
  exact congrArg (eval₂Hom · _ H) (Subsingleton.elim _ _)
theorem aux_sym_10539 [Field A] [Fintype σ] [Fintype K] (O : ValuationSubring A) (y : σ → A) (e : K ≃ σ) : aux_sym_9734 O (fun k => y (e k)) = aux_sym_9734 O y :=
  le_antisymm (Finset.sup_le fun k _ => Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ _))
    (Finset.sup_le fun i _ => (congrArg (O.valuation <| y ·) (e.apply_symm_apply i)).ge.trans
      (Finset.le_sup (f := fun k => O.valuation (y (e k))) (Finset.mem_univ _)))
variable [Fintype σ] [DecidableEq σ]
def aux_sym_1403 (μ : σ → Fin (g + 1)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => μ i
def aux_decl_187 (e : σ → K) (i : (σ → Fin (g + 1)) → Λ) : MvPolynomial (K ⊕ Λ) ℤ := ∑ μ, X (inr (i μ)) * ∏ s, X (inl (e s)) ^ (μ s : ℕ)
theorem aux_eq_lem_10785 [CommRing A] [Algebra ℤ A] (e : σ → K) (i : (σ → Fin (g + 1)) → Λ) (w : K → A) (m : Λ → A) :
    aeval (Sum.elim w m) (aux_decl_187 e i) = ∑ μ, m (i μ) * ∏ s, w (e s) ^ (μ s : ℕ) := by simp [aux_decl_187]
theorem ex [Field A] [CharZero A] {π : MvPolynomial σ ℚ} (h : π.totalDegree ≤ g) (w : σ → A) :
    ∑ μ : σ → Fin (g + 1), (π.coeff (aux_sym_1403 μ) : A) * ∏ s, w s ^ (μ s : ℕ) = aeval w π := by
  rw [aeval_def, eval₂_eq', Finset.sum_subset (s₂ := Finset.univ.image (aux_sym_1403 (g := g))) (fun d m => Finset.mem_image.2 ⟨fun i => ⟨d i,
    Nat.lt_succ_of_le ((monomial_le_degreeOf i m).trans ((degreeOf_le_totalDegree π i).trans h))⟩, Finset.mem_univ _,
      Finsupp.ext fun _ => rfl⟩) fun d _ n => by rw [notMem_support_iff.1 n, map_zero, zero_mul],
    Finset.sum_image fun _ _ _ _ h => _root_.funext fun i => Fin.ext (DFunLike.congr_fun h i)]
  rfl
theorem aux_decl_368 (h : card σ ≤ g) : Le 3 (T 0 g) (card (σ → Fin (g + 1))) := by
  rw [Fintype.card_fun, Fintype.card_fin]
  exact ((Le.aux_decl_256 (aux_le_lem_4708 0 g)).add .aux_sym_373).pow (.aux_decl_256 (aux_sym_8093 0 h))
theorem of_card_lem_11 (h : card σ ≤ g) (e : σ → K) (i : (σ → Fin (g + 1)) → Λ) : aux_sym_388 (T 4 g) (aux_decl_187 e i) :=
  have x : ∀ o, aux_sym_388 1 (X o : MvPolynomial (K ⊕ Λ) ℤ) := (aux_sym_3452 _ σ 0 0 0 0).2.2.1
  (aux_sym_3452 _ σ _ _ _ 0).1 (aux_decl_769 4 0 ((Le.add .aux_sym_373 ((Le.aux_decl_256 (aux_sym_8093 0 h)).mul (.aux_decl_256 (aux_le_lem_4708 0 g)))).add (aux_decl_368 h)))
    ((aux_sym_3452 _ _ (1 + card σ * g) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun μ _ => (aux_sym_3452 _ σ _ _ _ _).2.2.2.2.2.2.1 (x _)
      ((aux_sym_3452 _ σ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun s _ => (aux_sym_3452 _ σ _ g _ 0).1 ((mul_one _).trans_le (μ s).is_le)
        ((aux_sym_3452 _ σ 1 0 _ 0).2.2.2.2.2.2.2.1 (x _) _)).2).1
end AuxNs1258
open AuxNs1258
attribute [local irreducible] T W in
theorem aux_sym_8012 (ht : aux_sym_6091) : mvpolyAevalDef_98 := fun L κ B₀ A₁ A₂ ι 𝒜 τ ρ _ _ _ _ _ _ _ _ _ _ _ n g e D w S π₁ π₂ F p q s b dg cr aux_sym_425 c e0 d₁ d₂ aux_sym_6110 bs hF hq aux_sym_5923 => by
  classical
  have c₂ : card (B₀ ⊕ κ) ≤ g := le_of_add_le_right aux_sym_425.2.1
  have c₁ : card B₀ ≤ g := le_of_add_le_left (Fintype.card_sum.ge.trans c₂)
  have aux_sym_2756 : ∀ {σ : Type} {a} {P : MvPolynomial σ ℤ}, aux_sym_388 a P → a ≤ T 9 g → aux_sym_388 (T 9 g) P := fun h l => (aux_sym_3452 _ κ _ _ _ 0).1 l h
  let Λ := A₁ × (B₀ → Fin (g + 1)) ⊕ A₂ × (B₀ ⊕ κ → Fin (g + 1))
  let θ : (B₀ ⊕ κ) ⊕ A₁ ⊕ A₂ → MvPolynomial ((B₀ ⊕ κ) ⊕ Λ) ℤ :=
    Sum.elim (fun l => X (inl l)) (Sum.elim (fun a => aux_decl_187 inl fun μ => inl (a, μ)) fun a => aux_decl_187 id fun μ => inr (a, μ))
  have h_step_1057 : ∀ o, aux_sym_388 (T 4 g) (θ o) := by
    rintro (l | a | a)
    exacts [(aux_sym_3452 _ κ _ _ _ 0).1 (le_trans (by decide) (aux_lem_30024 4 g)) ((aux_sym_3452 _ κ 0 0 0 0).2.2.1 _), of_card_lem_11 c₁ _ _, of_card_lem_11 c₂ _ _]
  let lam : Λ → ℚ := Sum.elim (fun a => (π₁ a.1).coeff (aux_sym_1403 a.2)) fun a => (π₂ a.1).coeff (aux_sym_1403 a.2)
  have e1 : ∀ o, aeval (Sum.elim w fun l => (lam l : L)) (θ o) =
      Sum.elim w (Sum.elim (fun a => aeval (w ∘ inl) (π₁ a)) fun a => aeval w (π₂ a)) o := by
    rintro (l | a | a)
    exacts [aeval_X _ _, (aux_eq_lem_10785 _ _ _ _).trans (ex (d₁ a) (w ∘ inl)), (aux_eq_lem_10785 _ _ _ _).trans (ex (d₂ a) w)]
  have G : ∀ {a} j, a ≤ g → Le j (T 0 g) a := fun _ h => .aux_decl_256 (aux_sym_8093 0 h)
  obtain ⟨mu, h1, h2⟩ := ht L _ Λ ι 𝒜 n (T 9 g) e D w S lam (fun a => aeval θ (F a)) (fun a => card (ρ a)) (fun _ => card τ)
    (fun a i => θ (inr (inr (p a ((Fintype.equivFin _).symm i))))) (θ (inr (inr q))) (fun a k => s a ((Fintype.equivFin τ).symm k)) cr
    ⟨aux_sym_425.1, aux_sym_8093 9 aux_sym_425.2.1, fun l => (aux_sym_425.2.2 l).imp fun _ h => ⟨h.1, aux_sym_2756 h.2.1 (aux_le_lem_4708 9 g), h.2.2⟩⟩ (by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, add_assoc _ e]
      exact aux_decl_769 6 0 ((((G 3 (by omega)).mul (aux_decl_368 c₁)).add ((G 3 (by omega)).mul (aux_decl_368 c₂))).add (G 5 (by omega)))) e0
    (fun a => aux_sym_2756 ((aux_sym_3452 _ _ g _ _ 0).2.2.2.2.2.2.2.2.2.2.2.1 (aux_sym_6110 a) θ h_step_1057)
      (aux_decl_769 2 4 ((Le.aux_decl_256 (aux_le_lem_4708 4 g)).add ((Le.aux_decl_256 (aux_le_lem_4708 4 g)).mul (.aux_decl_256 le_rfl)))))
    (aux_sym_2756 (h_step_1057 _) (aux_le_lem_5015 (by omega) le_rfl)) (fun a => ⟨fun _ => aux_sym_2756 (h_step_1057 _) (aux_le_lem_5015 (by omega) le_rfl), fun _ => aux_sym_2756 (bs _ _) (aux_le_lem_4708 9 g)⟩)
    (fun a => by rw [comp_aeval_apply, _root_.funext e1]; exact hF a) ((e1 _).trans_ne hq) fun a i => by
      rw [e1, e1, _root_.funext fun O => aux_sym_10539 O (fun k => aeval w (s a k)) (Fintype.equivFin τ).symm]
      exact aux_sym_5923 a _
  refine ⟨fun a => ∑ μ, mu (inl (a, μ)) * ∏ t, (b t : aux_sym_7787) ^ (μ t : ℕ),
    fun x a => aeval (Sum.elim (fun l => ((Sum.elim b x l : auxDef_177) : aux_sym_7787)) mu) (θ (inr (inr a))), fun x u hu sp => ?_⟩
  have e2 : ∀ a, aeval (Sum.elim (fun l => ((Sum.elim b x l : auxDef_177) : aux_sym_7787)) mu) (aeval θ (F a)) = aeval u (F a) := fun a => by
    rw [comp_aeval_apply, hu]
    refine congrArg (aeval · _) (_root_.funext ?_)
    rintro (l | a | a)
    exacts [aeval_X _ _, aux_eq_lem_10785 _ _ _ _, rfl]
  subst hu
  refine ⟨fun a => (e2 _).symm.trans (h1 _ sp a), fun H H1 ne hH => ?_⟩
  obtain ⟨h3, h4⟩ := h2 AuxNs51.K (Sum.elim b x) H _ dg H1
    (fun f z => (map_eq_zero (algebraMap auxDef_177 aux_sym_7787)).1 ((aux_decl_338 _ _ f).trans (sp f z))) ne fun l =>
    (AuxNs3482.C.AuxNs5729.aux_eq_lem_7967 (algebraMap auxDef_177 aux_sym_7787) _).ge.trans (le_of_eq_of_le (b := aux_decl_372 ![1, ((Sum.elim b x l : auxDef_177) : aux_sym_7787)])
      (congrArg aux_decl_372 (_root_.funext (Fin.forall_fin_two.2 ⟨map_one (algebraMap auxDef_177 aux_sym_7787), rfl⟩))) (hH l))
  refine ⟨(e2 _).symm.trans_ne h3, fun a aux_sym_6589 => ?_⟩
  have := h4 a (Finset.univ.map .inl) fun O o => (aux_sym_6589 O fun l => o _ (Finset.mem_map_of_mem _ (Finset.mem_univ l))).imp fun ξ =>
    (aux_sym_10539 O (fun k => aeval (Sum.elim b x) (s a k)) (Fintype.equivFin τ).symm).trans
  rw [Finset.card_map] at this
  refine le_trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le (congrArg aux_decl_372 (_root_.funext fun i => ?_))
    (AuxNs5267.AuxNs223.aux_le_lem_6177 _ (Fintype.equivFin (ρ a)))) e.cast_nonneg) (this.trans (add_le_add ((AuxNs3482.C.AuxNs5729.aux_eq_lem_7967 (algebraMap auxDef_177 aux_sym_7787) _).ge.trans
      (le_of_eq_of_le (congrArg aux_decl_372 (_root_.funext fun i => aux_decl_338 _ _ _)) (AuxNs5267.AuxNs223.aux_le_lem_6177 (fun k => aeval (fun l => ((Sum.elim b x l : auxDef_177) : aux_sym_7787)) (s a k))
        (Fintype.equivFin τ).symm))) le_rfl))
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

end
end AuxNs3345.P
