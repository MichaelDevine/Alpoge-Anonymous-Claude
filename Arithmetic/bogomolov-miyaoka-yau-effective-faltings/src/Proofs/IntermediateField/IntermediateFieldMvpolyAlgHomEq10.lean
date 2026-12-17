module
public import Proofs.Galois.GaloisIntermediateFieldNumberField31
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEqZero11
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq47
public import Proofs.IntermediateField.IntermediateFieldMvpolyIdealEq6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

namespace AuxNs828
variable (S : AuxNs1802) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

private theorem aeval_eq_of_mvpoly_lem_114 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

private theorem eval_eq_of_mvpoly_lem_23 {w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E} {x y : Fin (S.r + 1) → S.E}
    {u : S.E} (h : (fun l => eval x (w l)) = u • y) {F : MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ}
    (hF : F.IsHomogeneous d) : eval x (bind₁ w F) = u ^ d * eval y F := by
  change aeval x (bind₁ w F) = u ^ d * aeval y F
  have h' : (fun i => aeval x (w i)) = u • y := h
  rw [aeval_bind₁, h', aeval_eq_of_mvpoly_lem_114 hF]

variable {S}
variable {ζ : Fin (S.r + 1) → K₀} {x : Fin (S.r + 1) → S.E} {J : AddSubgroup (S.G.AuxStruct13 K₀ × S.G.AuxStruct13 S.E)}

private theorem mem_of_mvpoly_aeval_lem_6
    (aux_sym_5952 : ∀ (Q : S.G.AuxStruct13 K₀) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.AuxNs346 (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.AuxStruct13 S.E, q.AuxNs346 (fun l => eval x (a l)) ∧ (Q, q) ∈ J) (c : S.G.AuxStruct13 S.E) :
    (S.const K₀ c, c) ∈ J := by
  obtain ⟨b, hb, hcb⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_175 (AuxNs3590.AuxStruct13.aux_lem_21389 c)
  have hc : (S.const K₀ c).AuxNs346 fun l => aeval ζ (C (c.1.rep l)) := by
    simp only [aeval_C]
    exact S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) (AuxNs3590.AuxStruct13.aux_lem_21389 c)
  obtain ⟨q, hq, h_step_53014⟩ := aux_sym_5952 _ _ hc b hb (by simpa using hcb)
  have hq' : q.AuxNs346 c.1.rep := by simpa using hq
  rwa [AuxNs3590.AuxStruct13.AuxNs346.ext hq' (AuxNs3590.AuxStruct13.aux_lem_21389 c)] at h_step_53014

private theorem mem_of_mvpoly_aeval_lem_2
    (aux_sym_5952 : ∀ (Q : S.G.AuxStruct13 K₀) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.AuxNs346 (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.AuxStruct13 S.E, q.AuxNs346 (fun l => eval x (a l)) ∧ (Q, q) ∈ J)
    {Z : S.G.AuxStruct13 K₀} {p : S.G.AuxStruct13 S.E} (aux_sym_5944 : Z.AuxNs346 ζ) (hp : p.AuxNs346 x) {o : Fin (S.r + 1)} (hΛ : S.ω.Λ o = ∅)
    (hxo : x o = 1) : (Z, p) ∈ J := by
  obtain ⟨q, hq, h_step_53014⟩ := aux_sym_5952 Z (fun l => X l) (by simpa using aux_sym_5944) o hΛ (by simp [hxo])
  have hq' : q.AuxNs346 x := by simpa using hq
  rwa [AuxNs3590.AuxStruct13.AuxNs346.ext hq' hp] at h_step_53014

end AuxNs828

open AuxNs828 in
theorem aux_lem_23530 : AuxNs828 := by
  intro _ _ SL aux_sym_8085 AC S K _ _ _ _ P _ S₀ G₀ h_step_11691 hG₀ o e he h0
  classical
  obtain ⟨aux_sym_6067, _, _, _, _, Y, hY, h_step_2905⟩ := h_step_11691.2.2.2
  have h_step_38199 : S.aux_sym_9847 Y = S₀ := aux_eq_lem_14015 S h_step_2905
  have h_step_16517 : S.AuxNs5559 Y Y := AC S aux_sym_6067 aux_sym_6067 Y Y hY (by
    rw [h_step_38199, ← h_step_2905]
    exact (S.aux_iff_lem_537 Y Y).2 fun q d _ h => h)
  obtain ⟨K₀, _, _, _, _, Z, aux_sym_5944, h_step_13794⟩ := hG₀.2.2.2
  have h_step_5945 : S.aux_sym_9847 Z = G₀ := aux_eq_lem_14015 S h_step_13794
  obtain ⟨m, hm, h_step_43070⟩ := AuxNs1802.AuxNs3413.aux_ne_zero_lem_470 S hG₀
  have h_step_21733 : S₀ ≤ G₀ := fun s hs => by
    obtain ⟨s', -, rfl⟩ := h_step_11691.2.2.1 m hm s hs
    exact h_step_43070 s' (AddSubgroup.mem_top s')
  have h_step_3359 : S₀ ≤ S.aux_sym_9847 Z := h_step_5945 ▸ h_step_21733
  have hloc : ∀ p, p ∈ G₀ → Z.AuxNs3351 S.E p := fun p hp => by
    have : p ∈ S.aux_sym_2671 Z := by rw [h_step_13794]; exact hp
    exact this
  have h_step_1054 : Z.AuxNs3351 S.E (0 : S.G.AuxStruct13 S.E) := hloc 0 G₀.zero_mem
  have he1 : e o = 1 := he.2.1
  have hro : Z.1.rep o ≠ 0 := AuxNs3590.AuxStruct13.AuxNs3351.aux_sym_356 h_step_1054 (AuxNs3590.AuxStruct13.aux_lem_21389 Z) h0
    (by rw [he1]; exact one_ne_zero)
  set ζ : Fin (S.r + 1) → K₀ := fun l => Z.1.rep l / Z.1.rep o with h_step_35449
  have hζ : Z.AuxNs346 ζ := by
    have := (AuxNs3590.AuxStruct13.aux_lem_21389 Z).smul (inv_ne_zero hro)
    convert this using 1
    funext l
    simp [h_step_35449, div_eq_inv_mul]
  have h_step_16860 : ζ o = 1 := div_self hro
  have hgen : IntermediateField.adjoin S.E (Set.range ζ) = ⊤ := AuxNs1802.AuxNs48.aux_sym_5582 S aux_sym_5944 hζ h_step_16860
  obtain ⟨n, Ψ, hn, h_step_39833, h_step_29186, h_step_48473, h_step_7612, h_step_46881, h_step_27721⟩ := aux_lem_23307 S SL Y hY h_step_16517 Z aux_sym_5944
  have hInv : ∀ s ∈ S₀, ∀ f : K₀ ≃ₐ[S.E] K₀,
      S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ s →
      S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Ψ = Ψ :=
    fun s hs f hf => alg_hom_eq_of_derivation_lem_9 S Y hY h_step_16517 S₀ h_step_2905 h_step_11691.2.2.1 Z aux_sym_5944 h_step_3359 Ψ h_step_7612 h_step_46881 h_step_27721 hs f hf
  obtain ⟨d, a, ha, h_step_42535⟩ := mvpoly_aeval_exists_of_intermediate_field_lem S hgen h_step_16860 Ψ
  obtain ⟨l₀, h_step_53007, hl₀⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_175 h_step_42535
  obtain ⟨g₀, hg₀, x₀, hx₀, -, h_step_18670⟩ := eval_ne_zero_of_mvpoly_aeval_lem_2 S hζ h_step_16860 (ha l₀) hl₀
  have h_step_55457 : g₀ ∈ G₀ := by rw [h_step_13794] at hg₀; exact hg₀
  obtain ⟨τ, hτ⟩ := AuxNs1802.AuxNs48.aux_lem_14754 S aux_sym_5944
  set σ : K₀ ≃ₐ[S.E] K₀ := τ (.ofAdd ⟨g₀, by rw [h_step_5945]; exact h_step_55457⟩)
  have h_step_28405 : S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ g₀ := hτ _
  obtain ⟨J₀, h_step_50532, h_step_55081, h_step_7615⟩ := mvpoly_aeval_ne_zero_lem_42 S hζ h_step_16860 h0 he1 h_step_1054
  obtain ⟨w, h_step_22276, hw0⟩ := mvpoly_aeval_exists_lem_2 S hζ h_step_16860 h0 he1 h_step_1054 g₀
  have h_step_21113 := aeval_of_mvpoly_alg_hom_lem_4 S hζ (σ : K₀ →ₐ[S.E] K₀) (by rw [h_step_28405]; exact h_step_22276) ha h_step_42535
  rw [zero_add] at hw0
  obtain ⟨u, hu, h_step_54074⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_11091 hx₀ hw0
  have h_step_10306 : eval e (bind₁ w (a l₀)) ≠ 0 := by
    rw [eval_eq_of_mvpoly_lem_23 S h_step_54074 (ha l₀)]
    exact mul_ne_zero (pow_ne_zero _ hu) h_step_18670
  obtain ⟨h_step_21384, -, h_step_11338⟩ := h_step_50532 _ _ h_step_21113 l₀ h_step_53007 h_step_10306
  set Φ := S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Ψ - S.const K₀ h_step_21384 with h_step_8332
  have h_step_6692 : (Φ, (0 : S.G.AuxStruct13 S.E)) ∈ J₀ := by
    have := J₀.sub_mem h_step_11338 (mem_of_mvpoly_aeval_lem_6 h_step_50532 h_step_21384)
    rwa [Prod.mk_sub_mk, sub_self] at this
  have h_step_48295 : (Z, (0 : S.G.AuxStruct13 S.E)) ∈ J₀ := mem_of_mvpoly_aeval_lem_2 h_step_50532 hζ h0 he.1 he1
  obtain ⟨f', h_step_10384, h_step_50495⟩ := h_step_55081 _ _ h_step_6692
  obtain ⟨c, hc, hce⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_11091 h0 h_step_50495
  obtain ⟨N, hN⟩ : ∃ N, ∀ l, (f' l).totalDegree ≤ N :=
    ⟨Finset.univ.sup fun l => (f' l).totalDegree, fun l => Finset.le_sup (f := fun l => (f' l).totalDegree) (Finset.mem_univ l)⟩
  choose F hF h_step_49166 using fun l => mvpoly_aeval_eq_lem_117 (f' l) o N (hN l)
  set f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l => C c⁻¹ * F l with h_step_21895
  have hfh : ∀ l, (f l).IsHomogeneous N := fun l => (hF l).C_mul _
  have h_step_54239 : ∀ l, aeval ζ (f l) = algebraMap S.E K₀ c⁻¹ * aeval ζ (f' l) := fun l => by
    simp only [h_step_21895, map_mul, aeval_C, h_step_49166 l K₀ ζ h_step_16860]
  have hfe : ∀ l, eval e (f l) = e l := fun l => by
    have h1 := h_step_49166 l S.E e he1
    have h2 := congrFun hce l
    change eval e (F l) = eval e (f' l) at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    simp only [h_step_21895, eval_mul, eval_C, h1, h2, inv_mul_cancel_left₀ hc]
  have h_step_15663 : Φ.AuxNs346 fun l => aeval ζ (f l) := by
    have := h_step_10384.smul (u := algebraMap S.E K₀ c⁻¹) (by simpa using hc)
    convert this using 1
    funext l
    simp [h_step_54239 l]
  have h_step_55234 : Φ - n • Z = S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (Ψ - n • Z) +
      S.const K₀ (n • g₀) - S.const K₀ h_step_21384 := by
    rw [h_step_8332, map_sub, map_nsmul, h_step_28405, map_nsmul (S.const K₀), smul_add]
    abel
  have h_step_25662 : S.AuxNs5559 Y (Φ - n • Z) := by
    rw [h_step_55234, aux_iff_lem_1221 S]
    intro D
    have h1 := (aux_iff_lem_1221 S).1 (aux_lem_4360 S h_step_39833 σ) D
    exact (h1.add (AuxNs2172.const _)).aux_sym_60 (AuxNs2172.const _)
  have aux_sym_6035 : (Φ - n • Z).AuxNs3351 S.E (0 : S.G.AuxStruct13 S.E) := by
    have := J₀.sub_mem h_step_6692 (J₀.nsmul_mem h_step_48295 n)
    rw [Prod.smul_mk, nsmul_zero, Prod.mk_sub_mk, sub_zero] at this
    exact h_step_7615 _ _ this
  have h_step_16088 : ∀ q : S.G.AuxStruct13 S.E, (Φ - n • Z).AuxNs3351 S.E q → q ∈ S₀ := fun q hq => by
    have h := aux_sym_8085 S aux_sym_6067 K₀ Y (Φ - n • Z) hY h_step_25662 q hq 0 aux_sym_6035
    rw [sub_zero, h_step_38199] at h
    exact h
  have hΦinv : ∀ s (hs : s ∈ S₀), S.G.map S.homogeneous
      (((τ (.ofAdd ⟨s, h_step_3359 hs⟩) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Φ = Φ := by
    intro s hs
    set h_step_37754 : K₀ ≃ₐ[S.E] K₀ := τ (.ofAdd ⟨s, h_step_3359 hs⟩)
    have h_step_52148 : S.G.map S.homogeneous ((h_step_37754 : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ s := hτ _
    have h_step_11658 : S.G.map S.homogeneous ((σ.symm : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z - S.const K₀ g₀ := by
      have h := alg_hom_lem_5 S σ Z
      rw [h_step_28405, map_add, aux_lem_347] at h
      exact eq_sub_of_add_eq h
    have hconj : S.G.map S.homogeneous
        (((σ.trans (h_step_37754.trans σ.symm) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z =
        Z + S.const K₀ s := by
      simp only [alg_hom_lem_164, h_step_28405, map_add, h_step_52148, h_step_11658, map_sub, aux_lem_347]
      abel
    have h := hInv s hs _ hconj
    simp only [alg_hom_lem_164] at h
    have h' := congrArg (S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k)) h
    rw [aux_eq_lem_15723] at h'
    rw [h_step_8332, map_sub, h', aux_lem_347]
  refine ⟨n, f, hn, hfe, fun p hp x hx hxo h_step_4748 => ?_⟩
  have h_step_50881 := hloc p hp
  obtain ⟨J, hJ1, -, aux_sym_9446⟩ := mvpoly_aeval_ne_zero_lem_42 S hζ h_step_16860 hx hxo h_step_50881
  obtain ⟨p', hp', h_step_26413⟩ := hJ1 Φ f h_step_15663 o he.1 h_step_4748
  refine ⟨p', hp', ?_, fun s hs y hy hyo h_step_52054 => ?_⟩
  · have h_step_44086 := mem_of_mvpoly_aeval_lem_2 hJ1 hζ hx he.1 hxo
    have := J.sub_mem h_step_26413 (J.nsmul_mem h_step_44086 n)
    rw [Prod.smul_mk, Prod.mk_sub_mk] at this
    exact h_step_16088 _ (aux_sym_9446 _ _ this)
  · obtain ⟨w', h_step_45084, h_step_11646⟩ := mvpoly_aeval_exists_lem_2 S hζ h_step_16860 hx hxo h_step_50881 s
    have h_step_52148 : S.G.map S.homogeneous
        (((τ (.ofAdd ⟨s, h_step_3359 hs⟩) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z =
        Z + S.const K₀ s := hτ _
    have h_step_43393 := aeval_of_mvpoly_alg_hom_lem_4 S hζ _ (by rw [h_step_52148]; exact h_step_45084) hfh h_step_15663
    rw [hΦinv s hs] at h_step_43393
    obtain ⟨v, aux_sym_6589, hvy⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_11091 hy h_step_11646
    have aux_sym_398 : ∀ l, eval x (bind₁ w' (f l)) = v ^ N * eval y (f l) := fun l => eval_eq_of_mvpoly_lem_23 S hvy (hfh l)
    obtain ⟨q, hq, h_step_53014⟩ := hJ1 Φ _ h_step_43393 o he.1 (by rw [aux_sym_398]; exact mul_ne_zero (pow_ne_zero _ aux_sym_6589) h_step_52054)
    have h0q := J.sub_mem h_step_53014 h_step_26413
    rw [Prod.mk_sub_mk, sub_self] at h0q
    have hqp : q = p' := sub_eq_zero.1 (aux_eq_zero_lem_2082 S (aux_sym_9446 _ _ h0q))
    have hq' := hq.smul (inv_ne_zero (pow_ne_zero N aux_sym_6589))
    have h_step_55675 : (fun l => eval y (f l)) = (v ^ N)⁻¹ • fun l => eval x (bind₁ w' (f l)) := by
      funext l
      simp only [aux_sym_398, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero N aux_sym_6589)]
    rw [← hqp, h_step_55675]
    exact hq'

end AuxNs3019.AuxNs3294
