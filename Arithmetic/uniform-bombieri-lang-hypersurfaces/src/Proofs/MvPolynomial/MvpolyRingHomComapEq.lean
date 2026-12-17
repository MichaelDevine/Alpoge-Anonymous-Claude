import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq5
import Proofs.IntermediateField.IntermediateFieldTraceRingHomMem
import Proofs.IntermediateField.IntermediateFieldIff
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs9

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone

open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938

namespace AuxNs1329

variable (Q : System)

theorem aeval_eq_of_mvpoly_lem_4 {σ K L : Type} [Field K] [Field L] (ρ : K →+* L) (y : σ → K)
    (P : MvPolynomial σ ℤ) : aeval (ρ ∘ y) P = ρ (aeval y P) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem eq_of_ring_hom_lem_19 {K L : Type} [Field K] [Field L] (ρ : K →+* L) (μ : K) (y : Fin Q.N → K) :
    ρ ∘ Q.aux_sym_226 μ y = Q.aux_sym_226 (ρ μ) (ρ ∘ y) := by
  funext p
  simp only [Function.comp_apply, System.aux_sym_226, map_mul, map_zpow₀]

theorem aux_eq_lem_8589 {L : Type} [Field L] {μ : L} (hμ : μ ≠ 0) (y : Fin Q.N → L) :
    Q.aux_sym_226 μ (Q.aux_sym_226 μ⁻¹ y) = y := by
  funext p
  simp only [System.aux_sym_226]
  rw [← mul_assoc, ← mul_zpow, mul_inv_cancel₀ hμ, one_zpow, one_mul]

theorem aux_eq_lem_11081 {L : Type} [Field L] {μ : L} (hμ : μ ≠ 0) (y : Fin Q.N → L) :
    Q.aux_sym_226 μ⁻¹ (Q.aux_sym_226 μ y) = y := by
  funext p
  simp only [System.aux_sym_226]
  rw [← mul_assoc, ← mul_zpow, inv_mul_cancel₀ hμ, one_zpow, one_mul]

theorem of_ring_hom_lem_58 {K L : Type} [Field K] [Field L] (ρ : K →+* L) (x : Fin Q.N → K)
    (hx : Q.aux_decl_954 x) : Q.aux_decl_954 (ρ ∘ x) := by
  obtain ⟨h1, l, h2⟩ := hx
  refine ⟨fun i => by rw [aeval_eq_of_mvpoly_lem_4, h1 i, map_zero], l, ?_⟩
  rw [aeval_eq_of_mvpoly_lem_4]
  exact (map_ne_zero ρ).mpr h2

theorem mem_of_ring_hom_lem_10 {K L : Type} [Field K] [Field L] (ρ : K →+* L) (y : Fin Q.N → K)
    (z : Fin Q.r × (Fin Q.N → K)) (hz : z ∈ Q.aux_sym_4531 y) :
    (z.1, ρ ∘ z.2) ∈ Q.aux_sym_4531 (ρ ∘ y) := by
  rw [System.aux_sym_4531, Set.mem_ofPred_eq] at hz ⊢
  obtain ⟨b, hb⟩ := hz
  refine ⟨ρ ∘ b, fun i => ?_⟩
  have e : Sum.elim (ρ ∘ y) (Sum.elim (ρ ∘ z.2) (ρ ∘ b)) =
      ρ ∘ Sum.elim y (Sum.elim z.2 b) := by
    funext t
    rcases t with t | t | t <;> rfl
  show aeval (Sum.elim (ρ ∘ y) (Sum.elim (ρ ∘ z.2) (ρ ∘ b))) (Q.aux_sym_3958 z.1 i) = 0
  rw [e, aeval_eq_of_mvpoly_lem_4, hb i, map_zero]

theorem aux_eq_lem_2414 {K L : Type} [Field K] [CharZero K] [Field L] (ρ : K →+* L)
    (x : Fin Q.N → K) (μ : L) (hQ : Q.AuxNs263) (hx : Q.aux_decl_954 x) (hμ : μ ≠ 0)
    (hs : Q.AuxNs55 x) :
    Q.aux_sym_4531 (Q.aux_sym_226 μ (ρ ∘ x)) = (fun z => (z.1, Q.aux_sym_226 μ (ρ ∘ z.2))) '' Q.aux_sym_4531 x := by
  have : CharZero L := (RingHom.charZero_iff ρ.injective).mp inferInstance
  have h_step_55826 : Q.aux_decl_954 (ρ ∘ x) := of_ring_hom_lem_58 Q ρ x hx
  have hp := (hQ.point L (ρ ∘ x) h_step_55826).2.2.2
  ext z
  constructor
  · intro hz
    have h1 := ((hQ.point L _ (hp μ hμ).1).2.2.2 μ⁻¹ (inv_ne_zero hμ)).2 z hz
    rw [aux_eq_lem_11081 Q hμ] at h1
    obtain ⟨z', hz', e⟩ := hs L ρ _ h1
    refine ⟨z', hz', ?_⟩
    rw [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    show (z'.1, Q.aux_sym_226 μ (ρ ∘ z'.2)) = z
    rw [← e1, ← e2, aux_eq_lem_8589 Q hμ]
  · rintro ⟨z', hz', rfl⟩
    have h2 := (hp μ hμ).2 (z'.1, ρ ∘ z'.2) (mem_of_ring_hom_lem_10 Q ρ x z' hz')
    dsimp only at h2 ⊢
    exact h2

theorem aux_eq_lem_4740 {K L : Type} [Field K] [Field L] (ρ : K →+* L) (x : Fin Q.N → K) (μ : L)
    (hQ : Q.AuxNs263) (p : Fin Q.N) : Q.pow (Q.aux_sym_226 μ (ρ ∘ x)) p = μ ^ Q.W * ρ (Q.pow x p) := by
  unfold System.pow System.aux_sym_226
  split_ifs with h
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, Q.wt p = t :=
      ⟨(Q.wt p).toNat, (Int.toNat_of_nonneg h.le).symm⟩
    have hdvd : t ∣ Q.W := by
      have := hQ.weights.2.1 p h.ne'
      rw [ht] at this
      exact Int.natCast_dvd_natCast.mp this
    rw [ht, Int.toNat_natCast, zpow_natCast, mul_pow, ← pow_mul, Nat.mul_div_cancel' hdvd,
      Function.comp_apply, map_pow]
  · simp

theorem of_ring_hom_comap_lem_2 {K L : Type} [Field K] [CharZero K] [Field L] (ρ : K →+* L)
    (x : Fin Q.N → K) (μ : L) (hQ : Q.AuxNs263) (hx : Q.aux_decl_954 x) (hμ : μ ≠ 0) (hs : Q.AuxNs55 x)
    (O : ValuationSubring L) (a : K) (hb : Q.AuxNs1162 x (O.comap ρ) a) :
    Q.AuxNs1162 (Q.aux_sym_226 μ (ρ ∘ x)) O (μ * ρ a) := by
  intro z hz
  rw [aux_eq_lem_2414 Q ρ x μ hQ hx hμ hs] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  obtain ⟨p, hp, hle⟩ := hb z' hz'
  refine ⟨p, hp, ?_⟩
  obtain ⟨c, hc⟩ := (ValuationSubring.valuation_le_iff _ _ _).mp hle
  refine (ValuationSubring.valuation_le_iff _ _ _).mpr
    ⟨⟨ρ c, ValuationSubring.mem_comap.mp c.2⟩, ?_⟩
  show ρ c * (Q.aux_sym_226 μ (ρ ∘ z'.2) p) = (μ * ρ a) ^ Q.wt p
  simp only [System.aux_sym_226, Function.comp_apply]
  rw [mul_zpow, ← map_zpow₀ ρ, ← hc, map_mul]
  ring

end AuxNs1329

theorem AuxNs1329 : auxDef_1866 := by
  intro Q K L _ _ _ ρ x μ hQ hx hμ
  have : CharZero L := (RingHom.charZero_iff ρ.injective).mp inferInstance
  have h_step_55826 := AuxNs1329.of_ring_hom_lem_58 Q ρ x hx
  refine ⟨((hQ.point L _ h_step_55826).2.2.2 μ hμ).1, AuxNs1329.aux_eq_lem_4740 Q ρ x μ hQ,
    fun hs => ⟨?_,
    AuxNs1329.aux_eq_lem_2414 Q ρ x μ hQ hx hμ hs,
    fun O a hb => AuxNs1329.of_ring_hom_comap_lem_2 Q ρ x μ hQ hx hμ hs O a hb⟩⟩
  intro L' _ ρ' z hz
  have e : ρ' ∘ Q.aux_sym_226 μ (ρ ∘ x) = Q.aux_sym_226 (ρ' μ) ((ρ'.comp ρ) ∘ x) := by
    rw [AuxNs1329.eq_of_ring_hom_lem_19]
    rfl
  rw [e, AuxNs1329.aux_eq_lem_2414 Q (ρ'.comp ρ) x (ρ' μ) hQ hx ((map_ne_zero ρ').mpr hμ) hs]
    at hz
  obtain ⟨z', hz', rfl⟩ := hz
  refine ⟨(z'.1, Q.aux_sym_226 μ (ρ ∘ z'.2)), ?_, ?_⟩
  · rw [AuxNs1329.aux_eq_lem_2414 Q ρ x μ hQ hx hμ hs]
    exact ⟨z', hz', rfl⟩
  · show (z'.1, Q.aux_sym_226 (ρ' μ) ((ρ'.comp ρ) ∘ z'.2)) =
      (z'.1, ρ' ∘ Q.aux_sym_226 μ (ρ ∘ z'.2))
    rw [AuxNs1329.eq_of_ring_hom_lem_19]
    rfl

end aux_sym_5167.aux_sym_7962.Cone
