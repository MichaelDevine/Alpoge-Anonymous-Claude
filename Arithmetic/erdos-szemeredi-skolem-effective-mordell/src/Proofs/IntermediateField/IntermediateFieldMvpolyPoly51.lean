module

public import Proofs.MvPolynomial.MvpolyPolyAlgHom12
public import Proofs.MvPolynomial.MvpolyPolyAlgHomEq5
public import Proofs.MvPolynomial.MvpolyPolyFinset8
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly64
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly66
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly67
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5803

open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 Fintype

namespace AuxNs1734

theorem alg_hom_lem_136 {τ K L : Type} [CommRing K] [CommRing L] [Algebra K L] {y : τ → K} {x : K}
    {g : ℕ} (Z : L) (hx : aux_sym_9536 g y x) :
    aux_sym_9536 g (fun o : Option τ => o.elim Z fun i => algebraMap K L (y i)) (algebraMap K L x) := by
  obtain ⟨H, hH, hb, aux_sym_6589⟩ := hx
  refine ⟨rename (Option.map some) H, fun h => hH ?_, (aux_lem_31905 _ _ g g H H).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
  · exact rename_injective _ (Option.map_injective (Option.some_injective _)) (by simpa using h)
  · rw [aeval_rename]
    have hc : ((fun o : Option (Option τ) => o.elim (algebraMap K L x) fun o =>
        o.elim Z fun i => algebraMap K L (y i)) ∘ Option.map some) =
        (algebraMap K L) ∘ (fun o : Option τ => o.elim x y) := by
      funext o; cases o <;> rfl
    rw [hc]
    have h1 := MvPolynomial.eval₂_comp_left (algebraMap K L) (algebraMap ℤ K) (fun o : Option τ => o.elim x y) H
    have h2 : (algebraMap K L).comp (algebraMap ℤ K) = algebraMap ℤ L := RingHom.ext_int _ _
    rw [h2] at h1
    change eval₂ (algebraMap ℤ L) _ H = 0
    rw [← h1]
    change algebraMap K L (aeval (fun o : Option τ => o.elim x y) H) = 0
    rw [aux_sym_6589, map_zero]

theorem of_mvpoly_poly_lem_79 {L : Type} [Field L] [CharZero L] {r : ℕ} (t : Fin r → L)
    (W : Polynomial (MvPolynomial (Fin r) ℤ)) (hW : W.Monic) (z : L) (hz : W.eval₂ (aeval t).toRingHom z = 0) :
    IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → L)) (Set.range t)) z := by
  let S := Algebra.adjoin (gen (Empty.elim : Empty → L)) (Set.range t)
  let φ : MvPolynomial (Fin r) ℤ →+* S :=
    (aeval fun j => (⟨t j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : S)).toRingHom
  have hφ : (algebraMap S L).comp φ = (aeval t).toRingHom := MvPolynomial.ringHom_ext (fun _ => by simp)
    (fun j => by simp [φ])
  refine ⟨W.map φ, hW.map φ, ?_⟩
  rw [Polynomial.eval₂_map, hφ, hz]

theorem aeval_of_mvpoly_lem_77 {G : ℕ → ℕ} (h_step_50180 : AuxNs32.aux_sym_309 G) (E : AuxNs1828) {ι : Type} (v : ι → E.K) {g : ℕ}
    (aux_sym_6589 : ∀ o, aux_sym_9536 g E.y (v o)) (p : MvPolynomial ι ℤ) (hp : aux_sym_388 g p) :
    aux_sym_9536 (G g) E.y (aeval v p) := by
  refine (h_step_50180 E g ι).1 v _ aux_sym_6589 ⟨p, 1, hp, ?_, by simp, by simp⟩
  simpa using mvpoly_lem_310 (σ := ι) (g := g) 1 (by simp [Nat.one_le_two_pow])

theorem exists_of_card_lem_5 (hA : algHomOptionDef_3) (hB : AuxNs4073) (hC : mvpolyPolyAlgHomDef_4)
    (hD : mvpolyPolyAevalDef_17) {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs210 G) (E : AuxNs1828) (s ρ : ℕ)
    {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] [Nonempty E.τ] (w : ι → E.K) (θ : α → ι) (u : β → ι)
    (T : E.τ → α) (hw : E.AuxStruct302 s w) (hcard : card α + card β + ρ ≤ s) (h_step_24697 : w ∘ θ ∘ T = E.y)
    (aux_sym_3753 : ∃ a, w (θ a) = 1) (hu : w ∘ u ≠ 0) (L : Type) [Field L] [CharZero L] [Algebra E.K L] (Z : L)
    (aux_sym_5944 : Transcendental E.K Z) : ∃ n, Nonempty (Cone (G^[99 ^ 2] s) ρ w θ u Z n) := by
  classical
  obtain ⟨a₀, ha₀⟩ := aux_sym_3753
  obtain ⟨⟨⟨-, h_step_50180, -, aux_sym_9857, h_step_20468, -, -, -, -, -, hInt, -⟩, -⟩, -, -, h_step_44574, hPL, -⟩ := id hT
  obtain ⟨i₀, hi₀⟩ : ∃ i, w (u i) ≠ 0 := by
    by_contra h; push_neg at h; exact hu (funext h)
  obtain ⟨hind, hbasis⟩ := hA E L Z aux_sym_5944
  let E' : AuxNs1828 := AuxNs1828.mk L (Option E.τ) (fun o => o.elim Z fun i => algebraMap E.K L (E.y i)) hind
  set lt : Option ι → L := aux_sym_2772 Z w with hlt
  have hs1 : 1 ≤ s := by have := Fintype.card_pos_iff.mpr ⟨a₀⟩; omega
  have h_step_55390 : ∀ o, aux_sym_9536 s E'.y (lt o) := by
    rintro (_ | l)
    · exact aux_sym_10705 hs1 (aux_lem_13324 E'.y none)
    · exact alg_hom_lem_136 Z (hw.2.2 l)
  have hX1 : ∀ o : Option ι, aux_sym_388 1 (X o : MvPolynomial (Option ι) ℤ) := fun o =>
    (aux_lem_31905 (Option ι) (Option ι) 1 1 0 0).2.2.1 o
  have h_step_46118 : ∀ g : ℕ, aux_sym_388 g (1 : MvPolynomial (Option ι) ℤ) := fun g => by
    simpa using mvpoly_lem_310 (σ := Option ι) (g := g) 1 (by simp [Nat.one_le_two_pow])
  set pr : β × α × α → L := aux_sym_3969 ρ θ u lt with hpr
  set sp : β × α × α → MvPolynomial (Option ι) ℤ := aux_sym_3969 ρ θ u (X : Option ι → MvPolynomial (Option ι) ℤ)
    with h_step_17003
  have aux_sym_2720 : ∀ q, aux_sym_388 (s + 3) (sp q) := fun q =>
    of_mvpoly_lem_82 (by omega) (of_mvpoly_lem_243 (of_mvpoly_lem_243 (of_mvpoly_lem_243 (hX1 _) (hX1 _))
      (of_mvpoly_lem_17 (hX1 _) ρ)) (hX1 _))
  have h_step_48725 : ∀ q, aeval lt (sp q) = pr q := fun q => by simp [h_step_17003, hpr, aux_sym_3969]
  set aux_sym_6377 : Option ι → MvPolynomial (Option ι) ℤ := fun o => o.elim (X none) fun l => X none * X (some l)
    with h_step_49521
  have h_step_17017 : ∀ o, aux_sym_388 (s + 3) (aux_sym_6377 o) := by
    rintro (_ | l)
    · exact of_mvpoly_lem_82 (by omega) (hX1 none)
    · exact of_mvpoly_lem_82 (by omega) (of_mvpoly_lem_243 (hX1 none) (hX1 (some l)))
  set c : Option ι → E.K := fun o => o.elim 1 w with h_step_12036
  set xs : Option ι → L := fun o => Z * algebraMap E.K (L) (c o) with h_step_28850
  have h_step_43818 : ∀ o, aeval lt (aux_sym_6377 o) = xs o := by
    rintro (_ | l) <;> simp [h_step_49521, h_step_28850, h_step_12036, hlt, aux_sym_2772]
  have h_step_35150 : ∀ o, aux_sym_9536 (s + 3) E'.y (lt o) := fun o => aux_sym_10705 (by omega) (h_step_55390 o)
  have hquot : ∀ (p : MvPolynomial (Option ι) ℤ), aux_sym_388 (s + 3) p → aux_sym_9536 (G (s + 3)) E'.y (aeval lt p) :=
    fun p hp => aeval_of_mvpoly_lem_77 h_step_50180 E' lt h_step_35150 p hp
  set g1 := G^[4] s with hg1
  have h_step_14571 : G (s + 3) ≤ g1 := aux_sym_8606.aux_le_lem_6 hG (i := 3) (aux_sym_8606.aux_le_lem_9459 hG 3 s)
  have h_step_51692 : s ≤ g1 := aux_sym_8606.aux_sym_582 hG 4 s
  have h_step_19443 : Fintype.card E'.τ ≤ g1 := by
    change Fintype.card (Option E.τ) ≤ g1
    rw [Fintype.card_option]
    exact (Nat.succ_le_succ hw.1).trans ((aux_sym_8606.aux_le_lem_9459 hG 1 s).trans (aux_sym_8606.aux_sym_3857 hG (by norm_num) le_rfl))
  have h_step_12139 : Fintype.card (β × α × α) ≤ g1 := by
    rw [Fintype.card_prod, Fintype.card_prod, ← mul_assoc]
    have h1 : Fintype.card β * Fintype.card α ≤ G^[1] s :=
      aux_sym_8606.aux_sym_351 hG (i := 0) (by simp; omega) (by simp; omega)
    have h2 : Fintype.card β * Fintype.card α * Fintype.card α ≤ G^[2] s :=
      aux_sym_8606.aux_sym_351 hG h1 (by have := aux_sym_8606.aux_sym_582 hG 1 s; omega)
    exact h2.trans (aux_sym_8606.aux_sym_3857 hG (by norm_num) le_rfl)
  have h_step_19653 : Fintype.card (Option ι) ≤ g1 := by
    rw [Fintype.card_option]
    exact (Nat.succ_le_succ hw.2.1).trans ((aux_sym_8606.aux_le_lem_9459 hG 1 s).trans (aux_sym_8606.aux_sym_3857 hG (by norm_num) le_rfl))
  have h_step_44374 : E'.AuxStruct302 g1 pr := ⟨h_step_19443, h_step_12139, fun q => aux_sym_10705 h_step_14571 (by rw [← h_step_48725]; exact hquot _ (aux_sym_2720 q))⟩
  have h_step_45613 : ∀ k, g1 ≤ k → E'.AuxStruct302 k xs := fun k hk => ⟨h_step_19443.trans hk, h_step_19653.trans hk, fun o =>
    aux_sym_10705 (h_step_14571.trans hk) (by rw [← h_step_43818]; exact hquot _ (h_step_17017 o))⟩
  obtain ⟨r, ℓ, hℓ, h_step_14620, h_step_14314, h_step_21053⟩ := h_step_44574 E' g1 Empty (β × α × α) Empty.elim pr
    ⟨h_step_19443, by simp, fun e => e.elim⟩ h_step_44374
  set t : Fin r → L := fun k => ∑ q, (ℓ k q : L) * pr q with ht
  have h_step_52496 : AlgebraicIndependent ℚ t := aux_lem_720 h_step_14314
  have h_step_43668 : pr (i₀, a₀, a₀) = Z * algebraMap E.K (L) (w (u i₀)) := by
    simp [hpr, aux_sym_3969, hlt, aux_sym_2772, ha₀]
  have h_step_32855 : ∀ i, pr (i₀, a₀, T i) =
      Z * algebraMap E.K (L) (w (u i₀)) * algebraMap E.K (L) (E.y i) := by
    intro i
    have h : w (θ (T i)) = E.y i := congrFun h_step_24697 i
    simp [hpr, aux_sym_3969, hlt, aux_sym_2772, ha₀, h]
  obtain ⟨aux_sym_4352, h_step_49594, h_step_56019⟩ := hbasis s ι w (u i₀) r t (fun l => hw.2.2 l) hi₀ h_step_52496
    (by rw [← h_step_43668]; exact h_step_21053 _) (fun i => by rw [← h_step_32855]; exact h_step_21053 _)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  set a : Fin (n + 2) → E.K := fun j => ∑ q, (ℓ j q : E.K) * (w (u q.1) * w (θ q.2.1) ^ ρ * w (θ q.2.2))
    with h_step_6211
  have aux_sym_7163 : t = fun j => Z * algebraMap E.K L (a j) := by
    funext j
    simp only [ht, h_step_6211, hpr, aux_sym_3969, hlt, aux_sym_2772, map_sum, map_mul, map_pow, map_intCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Option.elim]
    ring
  have h_step_36277 : AlgebraicIndependent ℚ (fun j => Z * algebraMap E.K L (a j)) := aux_sym_7163 ▸ h_step_52496
  have h_step_10291 : ∀ o, IsAlgebraic (gen t) (xs o) := by
    rintro (_ | l)
    · simpa [h_step_28850, h_step_12036] using h_step_49594
    · exact h_step_56019 l
  have h_step_5457 : ∀ o, ∃ (e : ℕ) (h : MvPolynomial (Fin (n + 2)) ℤ) (W : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
      e ≤ G (G g1) ∧ h.IsHomogeneous e ∧ aux_sym_388 (G (G g1)) h ∧ aeval t h ≠ 0 ∧ W.Monic ∧
        AuxNs4315 ((G (G g1) + 1) ^ 2) W ∧ W.eval₂ (aeval t).toRingHom (aeval t h * xs o) = 0 := by
    intro o
    have hnot : ¬ AlgebraicIndependent (gen t) fun _ : Unit => xs o := by
      rw [algebraicIndependent_unique_type_iff]
      exact fun h => h (h_step_10291 o)
    obtain ⟨P, hPb, hP0, i, hPi⟩ := aux_sym_9857 E' (G g1) (Fin (n + 2)) Unit t (fun _ => xs o) h_step_14620
      ⟨h_step_14620.1, by rw [Fintype.card_unit]; have := aux_sym_8606.aux_sym_117 hG g1; omega, fun _ => ((h_step_45613 (G g1) (aux_sym_8606.aux_sym_117 hG g1).le).2.2 o)⟩ hnot
    cases i
    rw [aux_sym_7163] at hP0 hPi ⊢
    exact hB E.K L Z aux_sym_5944 (n + 2) (G (G g1)) a (c o) P h_step_36277 hPb hP0 hPi
  choose e h W he hhom h_step_28942 aux_sym_8602 h_step_52881 h_step_39649 hWr using h_step_5457
  set d : MvPolynomial (Fin (n + 2)) ℤ := ∏ o, h o with h_step_42880
  set aux_sym_7311 : ℕ := ∑ o, e o with h_step_55502
  have h_step_20383 : d.IsHomogeneous aux_sym_7311 := IsHomogeneous.prod _ _ _ fun o _ => hhom o
  have aux_sym_6653 : aeval t d ≠ 0 := by
    rw [h_step_42880, map_prod]; exact Finset.prod_ne_zero_iff.mpr fun o _ => aux_sym_8602 o
  set cof : Option ι → MvPolynomial (Fin (n + 2)) ℤ := fun o => ∏ o' ∈ Finset.univ.erase o, h o' with h_step_26664
  have h_step_33619 : ∀ o, d = cof o * h o := fun o => (Finset.prod_erase_mul _ _ (Finset.mem_univ o)).symm
  set x' : Option ι → L := fun o => aeval t d * xs o with hx'
  have hQ : ∀ o, ((W o).scaleRoots (cof o)).Monic ∧
      ((W o).scaleRoots (cof o)).eval₂ (aeval t).toRingHom (x' o) = 0 := by
    intro o
    refine ⟨(Polynomial.monic_scaleRoots_iff _).2 (h_step_52881 o), ?_⟩
    have h1 := Polynomial.scaleRoots_eval₂_mul (p := W o) (aeval t).toRingHom (aeval t (h o) * xs o) (cof o)
    rw [hWr o, mul_zero] at h1
    have h2 : x' o = (aeval t).toRingHom (cof o) * (aeval t (h o) * xs o) := by
      simp only [hx', AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [h_step_33619 o, map_mul, mul_assoc]
    rw [h2, h1]
  obtain ⟨nn, hnn, hprim⟩ := hPL E' (G g1) (Fin (n + 2)) (Option ι) t xs h_step_14620
    (h_step_45613 (G g1) (aux_sym_8606.aux_sym_117 hG g1).le) h_step_10291
  obtain ⟨F, h_step_6425, h_step_27453⟩ := aux_lem_393 h_step_52496 x' nn (fun o => (W o).scaleRoots (cof o))
    (fun o => (hQ o).1) (fun o => (hQ o).2)
  set y : L := ∑ o, (nn o : L) * x' o with hy
  have h_step_35747 : y = aeval t d * ∑ o, (nn o : L) * xs o := by
    rw [hy, Finset.mul_sum]; refine Finset.sum_congr rfl fun o _ => ?_; simp only [hx']; ring
  set b : E.K := aeval a d * ∑ o, (nn o : E.K) * c o with hb
  have hyb : y = Z ^ (aux_sym_7311 + 1) * algebraMap E.K L b := by
    rw [h_step_35747, aux_sym_7163, AuxNs4073.aeval_lem_22 h_step_20383 Z a, hb, map_mul, map_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp only [h_step_28850, map_mul, map_intCast]
    ring
  have h_step_10987 := hC E.K L Z aux_sym_5944 (n + 2) (aux_sym_7311 + 1) a b F h_step_6425 (by intro P; rw [← hyb, ← aux_sym_7163]; exact h_step_27453 P)
  obtain ⟨N, aux_sym_4191, aux_sym_6804, h_step_41110, h_step_5868⟩ := mvpoly_poly_eq_zero_of_card_lem_2 hG hInt h_step_20468 E' (G g1) (n + 2) t h_step_14620 pr
    (h_step_12139.trans (aux_sym_8606.aux_sym_117 hG g1).le) (fun q => aux_sym_10705 (aux_sym_8606.aux_sym_117 hG g1).le (h_step_44374.2.2 q)) h_step_21053
  set aux_sym_6313 : Fin (n + 2) → MvPolynomial (Option ι) ℤ := fun j => ∑ q, C (ℓ j q) * sp q with hfp
  have h_step_6351 : ∀ j, aeval lt (aux_sym_6313 j) = t j := fun j => by simp [hfp, ht, h_step_48725, map_sum]
  set Y : MvPolynomial (Option ι) ℤ := aeval aux_sym_6313 d * ∑ o, C (nn o : ℤ) * aux_sym_6377 o with hY
  have hcomp : ∀ p : MvPolynomial (Fin (n + 2)) ℤ, aeval lt (aeval aux_sym_6313 p) = aeval t p := fun p => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      show (fun i => aeval lt (aux_sym_6313 i)) = t from funext h_step_6351]
  have h_step_4577 : aeval lt Y = y := by
    rw [hY, map_mul, hcomp, h_step_35747, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [map_mul, h_step_43818]
    simp
  have hgen : ∀ p : MvPolynomial (Fin (n + 2)) ℤ, aeval t p ∈ gen t := fun p => by
    induction p using MvPolynomial.induction_on with
    | C m => simpa using intCast_mem (gen t) m
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)
  have h_step_55259 : ∀ o, lt o ∈ IntermediateField.adjoin (gen t) {y} := by
    have hdm : aeval t d ∈ IntermediateField.adjoin (gen t) {y} :=
      IntermediateField.algebraMap_mem _ (⟨aeval t d, hgen d⟩ : gen t)
    have aux_sym_4395 : ∑ o, (nn o : L) * xs o ∈ IntermediateField.adjoin (gen t) {y} := by
      have : ∑ o, (nn o : L) * xs o = y / aeval t d := by rw [h_step_35747]; field_simp
      rw [this]
      exact div_mem (IntermediateField.mem_adjoin_simple_self _ _) hdm
    have hle := (IntermediateField.adjoin_simple_le_iff).2 aux_sym_4395
    have h_step_40428 : ∀ o, xs o ∈ IntermediateField.adjoin (gen t) {y} := fun o => hle (hprim o)
    rintro (_ | l)
    · simpa [h_step_28850, h_step_12036, hlt, aux_sym_2772] using h_step_40428 none
    · have : lt (some l) = xs (some l) / xs none := by
        simp only [h_step_28850, h_step_12036, hlt, aux_sym_2772, Option.elim, map_one, mul_one]
        field_simp [aux_sym_5944.ne_zero]
      rw [this]
      exact div_mem (h_step_40428 _) (h_step_40428 _)
  have it : ∀ k, G (G^[k] s) = G^[k + 1] s := fun k => (Function.iterate_succ_apply' G k s).symm
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] s → i ≤ j → x ≤ G^[j] s := fun hx hij => aux_sym_8606.up hG hx hij
  have aux_sym_1767 : ∀ k, s ≤ G^[k] s := fun k => aux_sym_8606.aux_sym_582 hG k s
  have aux_sym_7098 : s + 3 ≤ G^[3] s := aux_sym_8606.aux_le_lem_9459 hG 3 s
  have aux_sym_4939 : G g1 = G^[5] s := it 4
  have aux_sym_7803 : G (G g1) = G^[6] s := by rw [aux_sym_4939, it]
  have h_step_52847 : ∀ j, aux_sym_388 (G^[7] s) (aux_sym_6313 j) := fun j => by
    have h_step_12338 : ∀ q ∈ (Finset.univ : Finset (β × α × α)), aux_sym_388 (G^[5] s + (s + 3)) (C (ℓ j q) * sp q) :=
      fun q _ => of_mvpoly_lem_243 (mvpoly_lem_310 _ ((hℓ j q).trans (by rw [aux_sym_4939]; exact Nat.lt_two_pow_self.le))) (aux_sym_2720 q)
    refine of_mvpoly_lem_82 ?_ (card_sum_mem_of_mvpoly_lem_5 Finset.univ _ h_step_12338).1
    rw [Finset.card_univ]
    exact aux_sym_8606.aux_sym_266 hG (aux_sym_8606.aux_sym_266 hG (i := 5) le_rfl (up aux_sym_7098 (by norm_num))) (up h_step_12139 (by norm_num))
  have hdb : aux_sym_388 (G^[7] s) d := by
    refine of_mvpoly_lem_82 ?_ (card_sum_mem_of_mvpoly_lem_5 Finset.univ h fun o _ => h_step_28942 o).2
    rw [Finset.card_univ, aux_sym_7803]
    exact aux_sym_8606.aux_sym_351 hG (up h_step_19653 (by norm_num)) le_rfl
  have h_step_2366 : aux_sym_388 (G^[9] s) (aeval aux_sym_6313 d) := by
    refine of_mvpoly_lem_82 ?_ ((aux_lem_31905 (Fin (n + 2)) (Option ι) (G^[7] s) (G^[7] s) d 0).2.2.2.2.2.2.2.2.2.2.2.1
      hdb aux_sym_6313 h_step_52847)
    exact aux_sym_8606.aux_sym_266 hG (i := 8) (up le_rfl (by norm_num)) (aux_sym_8606.aux_sym_351 hG le_rfl le_rfl)
  have aux_sym_8090 : aux_sym_388 (G^[8] s) (∑ o, C (nn o : ℤ) * aux_sym_6377 o) := by
    have h_step_12338 : ∀ o ∈ (Finset.univ : Finset (Option ι)), aux_sym_388 (G^[6] s + (s + 3)) (C (nn o : ℤ) * aux_sym_6377 o) :=
      fun o _ => of_mvpoly_lem_243 (mvpoly_lem_310 _ ((hnn o).trans (by rw [aux_sym_7803]; exact Nat.lt_two_pow_self.le))) (h_step_17017 o)
    refine of_mvpoly_lem_82 ?_ (card_sum_mem_of_mvpoly_lem_5 Finset.univ _ h_step_12338).1
    rw [Finset.card_univ]
    exact aux_sym_8606.aux_sym_266 hG (aux_sym_8606.aux_sym_266 hG (i := 6) le_rfl (up aux_sym_7098 (by norm_num))) (up h_step_19653 (by norm_num))
  have h_step_5484 : aux_sym_388 (G^[10] s) Y :=
    of_mvpoly_lem_82 (aux_sym_8606.aux_sym_266 hG (i := 9) le_rfl (up le_rfl (by norm_num))) (of_mvpoly_lem_243 h_step_2366 aux_sym_8090)
  have h_step_21818 : aux_sym_9536 (G^[11] s) E'.y y := by
    rw [← h_step_4577, ← it]
    exact aeval_of_mvpoly_lem_77 h_step_50180 E' lt (fun o => aux_sym_10705 (aux_sym_1767 10) (h_step_55390 o)) Y h_step_5484
  have h_step_9053 : E'.AuxStruct302 (G^[11] s) t := AuxNs1828.AuxStruct302.mono' h_step_14620 (by rw [aux_sym_4939]; exact up le_rfl (by norm_num))
  have h_step_6147 := of_mvpoly_poly_lem_79 t F h_step_6425 y ((h_step_27453 F).2 dvd_rfl)
  have h_step_9688 : AuxNs4315 (G^[51] s) F := by
    have := hD G hG hT E' (G^[11] s) (n + 2) t y h_step_9053 h_step_52496 h_step_21818 h_step_6147 F h_step_6425 h_step_27453
    rwa [← Function.iterate_add_apply] at this
  have hn : n + 2 ≤ G^[5] s := by have := h_step_14620.2.1; simp only [Fintype.card_fin] at this; rwa [aux_sym_4939] at this
  have hed : aux_sym_7311 + 1 ≤ G^[8] s := by
    have h1 : aux_sym_7311 ≤ Fintype.card (Option ι) * G^[6] s := by
      rw [h_step_55502, ← aux_sym_7803]
      simpa [Finset.card_univ] using Finset.sum_le_card_nsmul Finset.univ e _ fun o _ => he o
    exact aux_sym_8606.aux_sym_266 hG (h1.trans (aux_sym_8606.aux_sym_351 hG (up h_step_19653 (by norm_num)) le_rfl))
      (up (hs1.trans (aux_sym_1767 0)) (by norm_num))
  have hN : N ≤ G^[14] s := by have := h_step_41110; rwa [aux_sym_4939, ← Function.iterate_add_apply] at this
  have h_step_35575 : ∀ q, AuxNs4315 (G^[14] s) (aux_sym_4191 q) := fun q => by
    have := (h_step_5868 q).2.1; rwa [aux_sym_4939, ← Function.iterate_add_apply] at this
  have toS : ∀ {x k : ℕ}, x ≤ G^[k] s → k ≤ 99 ^ 2 → x ≤ G^[99 ^ 2] s := fun hx hk => up hx hk
  have hsize : n + (aux_sym_7311 + 1) + N ≤ G^[99 ^ 2] s :=
    toS (aux_sym_8606.aux_sym_266 hG (i := 14) (aux_sym_8606.aux_sym_266 hG (i := 13) (up (i := 5) (by omega) (by norm_num))
      (up hed (by norm_num))) hN) (by norm_num)
  refine ⟨n, ⟨⟨aux_sym_7311 + 1, F, ℓ, N, y, Y, 1,
    ⟨hsize, of_mvpoly_poly_lem_116 (toS le_rfl (by norm_num)) h_step_9688,
      fun j q => (hℓ j q).trans (toS (le_of_eq aux_sym_4939) (by norm_num)),
      of_mvpoly_lem_82 (toS le_rfl (by norm_num)) h_step_5484, mvpoly_lem_310 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)⟩,
    ⟨Nat.succ_pos _, aux_sym_6804, by rw [map_one]; exact one_ne_zero⟩, h_step_6425, h_step_10987, h_step_52496, h_step_27453,
    fun q => ⟨aux_sym_4191 q, (h_step_5868 q).1, of_mvpoly_poly_lem_116 (toS le_rfl (by norm_num)) (h_step_35575 q), (h_step_5868 q).2.2⟩,
    ⟨by rw [map_one, map_one, one_mul]; exact h_step_4577.symm, h_step_55259⟩⟩⟩⟩

public theorem aux_lem_29766 (hA : algHomOptionDef_3) (hB : AuxNs4073) (hC : mvpolyPolyAlgHomDef_4)
    (hD : mvpolyPolyAevalDef_17) : AuxNs1734 := by
  intro G hG hT E s ρ ι α β _ _ _ _ w θ u T hw hcard h_step_24697 aux_sym_3753 hu
  obtain ⟨n, hn⟩ := exists_of_card_lem_5 hA hB hC hD hG hT E s ρ w θ u T hw hcard h_step_24697 aux_sym_3753 hu
    (RatFunc E.K) RatFunc.X RatFunc.transcendental_X
  exact ⟨RatFunc E.K, inferInstance, inferInstance, inferInstance, RatFunc.X, n, RatFunc.transcendental_X, hn⟩


end AuxNs1734

open AuxNs1734 in
public theorem aux_lem_28316 : AuxNs1734 :=
  aux_lem_29766 aux_lem_23211 aux_lem_29875 aux_lem_11273 aux_lem_9794

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5803
