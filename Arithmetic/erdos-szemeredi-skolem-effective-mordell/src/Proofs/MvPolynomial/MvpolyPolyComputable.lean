module
public import Proofs.MvPolynomial.MvpolyPrimeComputableIff
public import Proofs.WittVector.WittMvpolyIdealDefs
public import Proofs.MvPolynomial.MvpolyMatrixIdealDefs
public import Proofs.WittVector.WittMvpolyIdeal8
public import Proofs.General.AuxLemmas350
public import Proofs.Submodule.SubmoduleLinearMap3
public import Proofs.MvPolynomial.MvpolyPolyFinset
public import Proofs.MvPolynomial.MvpolyPolyRingHomIff
public import Proofs.MvPolynomial.MvpolyPolyRingHom14
public import Proofs.MvPolynomial.MvpolyPolyPrimeEqZero
public import Proofs.MvPolynomial.MvpolyFinsetCoeff10
public import Proofs.MvPolynomial.MvpolyCoeffAeval
public import Proofs.WittVector.WittMvpolyPolyEq

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs3439

open MvPolynomial AuxNs60

def auxDef_4581 (s p₁ b : ℕ) : ℕ → ℕ := fun _ => auxDef_13160 p₁ b s

theorem computable_lem_233 :
    Primrec fun x : ℕ × ℕ × ℕ × ℕ => auxDef_4581 x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  computable_lem_157.comp ((Primrec.fst.comp Primrec.snd).pair
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair Primrec.fst))

theorem computable_lem_845 :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => auxDef_4581 x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  computable_lem_233.to_comp

theorem of_mvpoly_poly_lem_24 {𝒞 : Cone} {s : ℕ} (hη : Fintype.card 𝒞.η ≤ s)
    (hq : ∀ y, ∃ q : Polynomial (MvPolynomial 𝒞.θ ℤ), q.Monic ∧ q.natDegree ≤ s ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I) : 𝒞.mvpolyPolyEvalDef_13 (s * s) := by
  choose q hq using hq
  refine ⟨q, fun y _ => ⟨(hq y).1, (hq y).2.2⟩, ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ s fun y _ => (hq y).2.1).trans ?_
  exact Nat.mul_le_mul_right s ((Finset.card_le_univ _).trans hη)

theorem aux_lem_19764 : mvpolyPrimeDef_12 :=
  aux_lem_18800 aux_lem_1901 aux_lem_14734

theorem aux_lem_21539 : primeCoeffAevalDef_3 := aux_lem_17360 aux_lem_9451

theorem aux_lem_29702 : primeCoeffDef_7 := aux_lem_14175 aux_lem_22060

theorem aux_lem_8933 : auxDef_6855 auxDef_7125 :=
  aux_lem_28762 aux_lem_4522 aux_lem_22593 aux_lem_19764 aux_lem_21539
    aux_lem_29702

theorem aux_lem_9820 : auxDef_1227 auxDef_13160 :=
  aux_lem_26830 aux_lem_8933

theorem aux_lem_15093 : auxDef_13266 auxDef_7125 :=
  aux_lem_16250 aux_lem_19764 aux_lem_21539 aux_lem_29702

theorem of_mvpoly_poly_lem_21 (𝒞 : Cone) (g e b p₁ s : ℕ) (hg : 0 < g)
    (hη : Fintype.card 𝒞.η ≤ s)
    (hq : ∀ y, ∃ q : Polynomial (MvPolynomial 𝒞.θ ℤ), q.Monic ∧ q.natDegree ≤ s ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I)
    (hA : 𝒞.mvpolyPolyPrimeDef_7 g e b p₁) : 𝒞.wittMvpolyPrimeDef_17 g e b (auxDef_4581 s p₁ b) :=
  aux_lem_8933 𝒞 g e b b p₁ (s * s) hg hA
    (of_mvpoly_poly_lem_24 hη hq) le_rfl (.inl rfl)

theorem aux_lem_32054 {𝒞 : Cone} {g b b' p₁ c : ℕ} (hg : 0 < g)
    (hA : 𝒞.mvpolyPolyPrimeDef_7 g (g * auxDef_4242 g - 2) b p₁) (hc : 𝒞.mvpolyPolyEvalDef_13 c)
    (hb : b ≤ b') : 𝒞.wittMvpolyPrimeDef_17 g (g * auxDef_4242 g - 2) b' fun _ => auxDef_7125 p₁ b' c :=
  aux_lem_8933 𝒞 g _ b b' p₁ c hg hA hc hb
    (.inr (.inr (aux_lt_lem_1118 hg)))

theorem of_mvpoly_lem_222 {𝒞 : Cone} (E : 𝒞.AuxNs844)
    {g b b' p₁ s N : ℕ} (hg : 0 < g) (hN : 0 < N)
    (h_step_32556 : ∀ G ∈ E.I, ∃ n : ℕ, (N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) ^ n * G ∈ 𝒞.I)
    (hΔ : ∀ α, ∃ n : ℕ, E.Δ α ∣ ((N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) * 𝒞.Δ α) ^ n)
    (hA : E.aux_decl_194.mvpolyPolyPrimeDef_7 g (g * auxDef_4242 g - 2) b p₁) (hs : 𝒞.AuxNs597 s)
    (hb : b ≤ b') :
    𝒞.wittMvpolyPrimeDef_17 g (g * auxDef_4242 g - 2) b' fun _ => auxDef_13160 (max p₁ N) b' s := by
  refine aux_lem_31401 (fun _ => ?_) (of_mvpoly_lem_389 E hN h_step_32556 hΔ
    (aux_lem_32054 hg hA
      (aux_lem_15645 E (aux_lem_10310 hs)) hb))
  unfold auxDef_13160 auxDef_7125
  omega

end aux_sym_5167.aux_sym_6953.AuxNs3439
