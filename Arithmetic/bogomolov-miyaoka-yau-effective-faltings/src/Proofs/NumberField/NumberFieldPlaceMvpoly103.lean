module
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe39
public import Proofs.Derivation.DerivationMvpolySubmoduleMem6
public import Proofs.NumberField.NumberFieldPlaceFinrankLe47
public import Proofs.MvPolynomial.MvpolyMatrixDetEq37

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs6053
open NumberField Height Module MvPolynomial aux_sym_5167.V

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def aux_decl_72 (Φ : ω.AuxNs1344 o ξ) : List (Fin Φ.n) → K → List (Fin Φ.n × K)
  | [], _ => []
  | j :: w, g => (j, linearMapListDef Φ w g) :: aux_decl_72 Φ w g

theorem eq_of_list_lem_58 (Φ : ω.AuxNs1344 o ξ) (w : List (Fin Φ.n)) (g : K) :
    (aux_decl_72 Φ w g).length = w.length := by
  induction w with
  | nil => rfl
  | cons j w ih => simp [aux_decl_72, ih]

theorem aux_mem_lem_1441 {F : Type} [Field F] (z : AuxStruct13 K F) {y : K} (h : z.val y ≠ 0) : y ∈ z.A := by
  by_contra hy
  exact h (by simp [AuxStruct13.val, hy])

theorem telescope (Φ : ω.AuxNs1344 o ξ) {F : Type} [Field F] (z : AuxStruct13 K F) (v : AbsoluteValue F ℝ)
    (w : List (Fin Φ.n)) (g : K)
    (hA : ∀ p ∈ aux_decl_72 Φ w g, p.2 ∈ z.A ∧ Φ.D p.1 p.2 / p.2 ∈ z.A ∧ Φ.D p.1 p.2 ∈ z.A)
    (h0 : z.val (linearMapListDef Φ w g) ≠ 0) :
    (∀ p ∈ aux_decl_72 Φ w g, Φ.D p.1 p.2 ≠ 0) ∧ z.val g ≠ 0 ∧
      -Real.log (v (z.val g)) = ((aux_decl_72 Φ w g).map fun p => Real.log (v (z.val (Φ.D p.1 p.2 / p.2)))).sum -
        Real.log (v (z.val (linearMapListDef Φ w g))) := by
  induction w with
  | nil => exact ⟨by simp [aux_decl_72], h0, by simp [aux_decl_72]⟩
  | cons j w ih =>
    have hu := hA (j, linearMapListDef Φ w g) List.mem_cons_self
    have h_step_32482 : z.val (Φ.D j (linearMapListDef Φ w g)) ≠ 0 := h0
    have h_step_18347 : Φ.D j (linearMapListDef Φ w g) ≠ 0 := fun h => h_step_32482 (by rw [h, z.aux_sym_290])
    have hu0 : linearMapListDef Φ w g ≠ 0 := fun h => h_step_18347 (by rw [h, map_zero])
    have hmul : z.val (Φ.D j (linearMapListDef Φ w g) / linearMapListDef Φ w g) * z.val (linearMapListDef Φ w g) =
        z.val (Φ.D j (linearMapListDef Φ w g)) := by
      rw [← z.aux_lem_585 hu.2.1 hu.1, div_mul_cancel₀ _ hu0]
    have hzu : z.val (linearMapListDef Φ w g) ≠ 0 := fun h => h_step_32482 (by rw [← hmul, h, mul_zero])
    have hq : z.val (Φ.D j (linearMapListDef Φ w g) / linearMapListDef Φ w g) ≠ 0 := fun h => h_step_32482 (by rw [← hmul, h, zero_mul])
    obtain ⟨ih1, ih2, ih3⟩ := ih (fun p hp => hA p (List.mem_cons_of_mem _ hp)) hzu
    refine ⟨fun p hp => ?_, ih2, ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact h_step_18347
      · exact ih1 p hp
    · rw [show aux_decl_72 Φ (j :: w) g = (j, linearMapListDef Φ w g) :: aux_decl_72 Φ w g from rfl, List.map_cons, List.sum_cons, ih3,
        eq_of_list_lem_65, ← hmul, map_mul, Real.log_mul (v.pos hq).ne' (v.pos hzu).ne']
      ring

theorem list_eq_lem_47 {α : Type} {p : α → Prop} (l : List α) (h : ∀ a ∈ l, p a) :
    ∃ L : List {a // p a}, L.map Subtype.val = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨L, hL⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    exact ⟨⟨a, h a List.mem_cons_self⟩ :: L, by simp [hL]⟩

theorem finset_sum_eq_of_list_lem {α : Type} (L : List α) (f : α → ℝ) {N : ℕ} (hN : L.length ≤ N) :
    ∑ s ∈ Finset.range N, ((L[s]?).map f).getD 0 = (L.map f).sum := by
  induction L generalizing N with
  | nil => simp
  | cons a L ih =>
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
      List.map_cons, List.sum_cons]
    rw [ih (by simpa using hN)]
    ring

theorem aeval_lem_22 {p : MvPolynomial (Fin (r + 1)) k} {e : ℕ} (hp : p.IsHomogeneous e) (c : K)
    (x : Fin (r + 1) → K) : aeval (fun l => c * x l) p = c ^ e * aeval x p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have aux_sym_8921 := hp (mem_support_iff.mp hα)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at aux_sym_8921
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

theorem aeval_eq_of_mvpoly_lem_200 {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k) {e : ℕ} {i : ι'}
    (hσ : (σ i).IsHomogeneous e) {b : Fin (r + 1)} (hb : ξ b ≠ 0) :
    aeval ξ (σ i) = auxDef_9070 ξ σ b i * ξ b ^ e := by
  have h : ξ = fun l => ξ b * (ξ l / ξ b) := funext fun l => by field_simp
  rw [auxDef_9070, mul_comm]
  conv_lhs => rw [h]
  exact aeval_lem_22 hσ _ _

theorem log_aeval_le_of_mvpoly_lem (Φ : ω.AuxNs1344 o ξ) {ι' : Type} [Finite ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    {e : ℕ} (hσ : ∀ i, (σ i).IsHomogeneous e) {F : Type} [Field F] (z : AuxStruct13 K F) (v : AbsoluteValue F ℝ)
    (b : Fin (r + 1)) (hb : ∀ l, v (z.val (ξ l)) ≤ v (z.val (ξ b))) (aux_sym_989 : z.val (ξ b) ≠ 0)
    (y : ι' × List (Fin Φ.n)) (hcf : auxDef_9070 ξ σ b y.1 ∈ z.A)
    (hA : ∀ p ∈ aux_decl_72 Φ y.2 (auxDef_9070 ξ σ b y.1), p.2 ∈ z.A ∧ Φ.D p.1 p.2 / p.2 ∈ z.A ∧ Φ.D p.1 p.2 ∈ z.A)
    {κ : ℝ} (hy : 1 ≤ κ * v (z.val (linearMapListDef Φ y.2 (auxDef_9070 ξ σ b y.1)))) :
    Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
      ((aux_decl_72 Φ y.2 (auxDef_9070 ξ σ b y.1)).map fun p => Real.log (v (z.val (Φ.D p.1 p.2 / p.2)))).sum +
        Real.log κ := by
  have h_step_11398 : ξ b ∈ z.A := aux_mem_lem_1441 z aux_sym_989
  have h_step_29888 : ξ b ≠ 0 := fun h => aux_sym_989 (by rw [h, z.aux_sym_290])
  have hw0 : z.val (linearMapListDef Φ y.2 (auxDef_9070 ξ σ b y.1)) ≠ 0 := by
    intro h
    rw [h, map_zero, mul_zero] at hy
    linarith
  obtain ⟨-, hg0, h_step_24092⟩ := telescope Φ z v y.2 _ hA hw0
  have h_step_22472 := v.pos hw0
  have hκ : 0 < κ := by
    by_contra h
    push_neg at h
    nlinarith
  have h_step_33534 : -Real.log (v (z.val (linearMapListDef Φ y.2 (auxDef_9070 ξ σ b y.1)))) ≤ Real.log κ := by
    have := Real.log_le_log (by norm_num) hy
    rw [Real.log_one, Real.log_mul hκ.ne' h_step_22472.ne'] at this
    linarith
  have h_step_24650 : 0 < v (z.val (ξ b)) := v.pos aux_sym_989
  have hsup : (⨆ l, v (z.val (ξ l))) = v (z.val (ξ b)) :=
    le_antisymm (ciSup_le hb) (le_ciSup (f := fun l => v (z.val (ξ l))) (Set.finite_range _).bddAbove b)
  have h_step_2030 : z.val (aeval ξ (σ y.1)) = z.val (auxDef_9070 ξ σ b y.1) * z.val (ξ b) ^ e := by
    rw [aeval_eq_of_mvpoly_lem_200 σ (hσ y.1) h_step_29888, z.aux_lem_585 hcf (pow_mem h_step_11398 e), z.aux_lem_531 h_step_11398]
  have h_step_25653 : 0 < v (z.val (auxDef_9070 ξ σ b y.1)) := v.pos hg0
  have h_step_3163 : 0 < v (z.val (auxDef_9070 ξ σ b y.1)) * v (z.val (ξ b)) ^ e := mul_pos h_step_25653 (pow_pos h_step_24650 e)
  have hle : v (z.val (auxDef_9070 ξ σ b y.1)) * v (z.val (ξ b)) ^ e ≤ ⨆ i, v (z.val (aeval ξ (σ i))) := by
    rw [← map_pow, ← map_mul, ← h_step_2030]
    exact le_ciSup (f := fun i => v (z.val (aeval ξ (σ i)))) (Set.finite_range _).bddAbove y.1
  have hc0 := h_step_25653.ne'
  have h_step_54353 := (pow_pos h_step_24650 e).ne'
  rw [hsup]
  calc Real.log (v (z.val (ξ b)) ^ e / ⨆ i, v (z.val (aeval ξ (σ i))))
      ≤ Real.log (v (z.val (ξ b)) ^ e / (v (z.val (auxDef_9070 ξ σ b y.1)) * v (z.val (ξ b)) ^ e)) :=
        Real.log_le_log (div_pos (pow_pos h_step_24650 e) (lt_of_lt_of_le h_step_3163 hle))
          (div_le_div_of_nonneg_left (pow_pos h_step_24650 e).le h_step_3163 hle)
    _ = -Real.log (v (z.val (auxDef_9070 ξ σ b y.1))) := by
        rw [show v (z.val (ξ b)) ^ e / (v (z.val (auxDef_9070 ξ σ b y.1)) * v (z.val (ξ b)) ^ e) =
          (v (z.val (auxDef_9070 ξ σ b y.1)))⁻¹ by field_simp, Real.log_inv]
    _ ≤ _ := by rw [h_step_24092]; linarith

end AuxNs6053

open NumberField Module MvPolynomial aux_sym_5167.V

theorem aux_lem_6721 : AuxNs6053 := by
  intro h_step_6363 k _ _ r ι ρ hρ ω K _ _ o ξ Φ ι' _ σ e hσ hNO
  classical
  haveI : Fintype ι' := Fintype.ofFinite ι'
  have hrel := fun b (hb : ξ b ≠ 0) => AuxNs6053.aux_lem_4896 Φ σ hNO b hb
  choose Y 𝒢 cs M hY using hrel
  let aux_sym_5393 : Fin (r + 1) → Finset (ι' × List (Fin Φ.n)) := fun b => if hb : ξ b ≠ 0 then Y b hb else ∅
  let h_step_18721 : Fin (r + 1) → Finset K := fun b => if hb : ξ b ≠ 0 then 𝒢 b hb else ∅
  let h_step_33869 : Fin (r + 1) → Finset k := fun b => if hb : ξ b ≠ 0 then cs b hb else ∅
  let aux_sym_8984 : Fin (r + 1) → ℕ := fun b => if hb : ξ b ≠ 0 then M b hb else 0
  let h_step_9998 : Finset (Fin (r + 1) × (ι' × List (Fin Φ.n))) :=
    Finset.univ.biUnion fun b => (aux_sym_5393 b).image fun y => (b, y)
  let N : ℕ := ∑ p ∈ h_step_9998, p.2.2.length
  let h_step_37508 : Finset (Fin Φ.n × K) :=
    h_step_9998.biUnion fun p => (AuxNs6053.aux_decl_72 Φ p.2.2 (AuxNs6053.auxDef_9070 ξ σ p.1 p.2.1)).toFinset
  let S' : Finset (Fin Φ.n × K) := h_step_37508.filter fun p => Φ.D p.1 p.2 ≠ 0
  let h_step_50711 : Finset k := insert 1 (Finset.univ.biUnion h_step_33869)
  obtain ⟨R, h_step_36900, hR, h_step_40470, hcons⟩ := AuxNs6053.number_field_place_le_of_finset_lem h_step_50711
  let h_step_55613 : ℕ := 1 + ∑ b, aux_sym_8984 b
  let h_step_48657 : Finset K := Finset.univ.biUnion h_step_18721 ∪ Finset.univ.image ξ ∪
    Finset.univ.biUnion (fun b => Finset.univ.image fun l => ξ l / ξ b) ∪
    Finset.univ.biUnion (fun b => Finset.univ.image fun i => AuxNs6053.auxDef_9070 ξ σ b i) ∪
    h_step_37508.biUnion fun p => {p.2, Φ.D p.1 p.2 / p.2, Φ.D p.1 p.2}
  have h_step_41736 := h_step_6363 k r ι ρ hρ ω K o ξ Φ {p // p ∈ S'} (fun β => β.1.2) (fun β => β.1.1)
    fun β => (Finset.mem_filter.1 β.2).2
  have hsum := AuxNs3590.aux_sym_270.aux_sym_39 (P := fun _ => _) (Finset.range N) fun _ _ => h_step_41736
  refine ⟨N, hsum.mono h_step_48657 0 fun d => ⟨d * (Real.log (h_step_55613 * h_step_36900) + Real.log R), ?_⟩⟩
  intro F _ _ hd z hz hk t ⟨T, ht⟩
  have h_step_50332 : ∀ b (hb : ξ b ≠ 0), ∀ g ∈ 𝒢 b hb, g ∈ z.A := fun b hb g hg =>
    hz g (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, by rw [show h_step_18721 b = 𝒢 b hb from dif_pos hb]; exact hg⟩)))))
  have h_step_25622 : ∀ b l, ξ l / ξ b ∈ z.A := fun b l =>
    hz _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, Finset.mem_image_of_mem (fun l => ξ l / ξ b) (Finset.mem_univ l)⟩))))
  have h_step_9206 : ∀ b i, AuxNs6053.auxDef_9070 ξ σ b i ∈ z.A := fun b i =>
    hz _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _,
      Finset.mem_image_of_mem (fun i => AuxNs6053.auxDef_9070 ξ σ b i) (Finset.mem_univ i)⟩)))
  have h_step_52752 : ∀ p ∈ h_step_37508, p.2 ∈ z.A ∧ Φ.D p.1 p.2 / p.2 ∈ z.A ∧ Φ.D p.1 p.2 ∈ z.A := fun p hp =>
    ⟨hz _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, by simp⟩)),
      hz _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, by simp⟩)),
      hz _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, by simp⟩))⟩
  have h_step_7153 : ∀ b (hb : ξ b ≠ 0), ∀ y ∈ Y b hb, (b, y) ∈ h_step_9998 := fun b hb y hy =>
    Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, by
      rw [show aux_sym_5393 b = Y b hb from dif_pos hb]; exact Finset.mem_image_of_mem _ hy⟩
  have h_step_12444 : ∀ q ∈ h_step_9998, ∀ p ∈ AuxNs6053.aux_decl_72 Φ q.2.2 (AuxNs6053.auxDef_9070 ξ σ q.1 q.2.1),
      p ∈ h_step_37508 := fun q hq p hp => Finset.mem_biUnion.2 ⟨q, hq, List.mem_toFinset.2 hp⟩
  let φ : k →+* F :=
    { toFun := fun c => z.val (algebraMap k K c)
      map_one' := by rw [map_one, z.aux_lem_319]
      map_mul' := fun a b => by rw [map_mul, z.aux_lem_585 (hk a) (hk b)]
      map_zero' := by rw [map_zero, z.aux_sym_290]
      map_add' := fun a b => by rw [map_add, z.aux_lem_530 (hk a) (hk b)] }
  have key : ∀ (f : F → ℝ) (v : AbsoluteValue F ℝ), (∀ x, f x = v x) → ∀ μ : ℝ, 1 ≤ μ →
      (∀ c ∈ h_step_50711, f (z.val (algebraMap k K c)) ≤ μ) →
      ∃ L : List {p // p ∈ S'}, L.length ≤ N ∧
        Real.log ((⨆ l, f (z.val (ξ l))) ^ e / ⨆ i, f (z.val (aeval ξ (σ i)))) ≤
          (L.map fun β => Real.log (f (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + Real.log (h_step_55613 * μ) ∧
        (IsNonarchimedean v → Real.log ((⨆ l, f (z.val (ξ l))) ^ e / ⨆ i, f (z.val (aeval ξ (σ i)))) ≤
          (L.map fun β => Real.log (f (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + Real.log μ) := by
    intro f v hf μ hμ hc
    obtain rfl : f = ⇑v := funext hf
    obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ (fun l => v (z.val (ξ l))) Finset.univ_nonempty
    have aux_sym_3753 : v (z.val (ξ o)) = 1 := by rw [Φ.aux_sym_9201.2.1, z.aux_lem_319, map_one]
    have aux_sym_989 : z.val (ξ b) ≠ 0 := fun h => by
      have := hbmax o (Finset.mem_univ _)
      rw [aux_sym_3753, h, map_zero] at this
      linarith
    have h_step_11398 := AuxNs6053.aux_mem_lem_1441 z aux_sym_989
    have h_step_29888 : ξ b ≠ 0 := fun h => aux_sym_989 (by rw [h, z.aux_sym_290])
    have hX := v.pos aux_sym_989
    have h_step_28292 : ∀ l, v (z.val (ξ l / ξ b)) ≤ 1 := fun l => by
      have h := z.aux_lem_585 (h_step_25622 b l) h_step_11398
      rw [div_mul_cancel₀ _ h_step_29888] at h
      have := hbmax l (Finset.mem_univ _)
      rw [h, map_mul] at this
      nlinarith
    have hcs : ∀ c ∈ cs b h_step_29888, v (z.val (algebraMap k K c)) ≤ μ := fun c hc' =>
      hc c (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, by
        rw [show h_step_33869 b = cs b h_step_29888 from dif_pos h_step_29888]; exact hc'⟩))
    obtain ⟨y, h_step_17675, hy1, hy2⟩ := hY b h_step_29888 F z (h_step_50332 b h_step_29888) hk v μ hμ hcs h_step_28292
    have hq := h_step_7153 b h_step_29888 y h_step_17675
    have h_step_43492 := fun p hp => h_step_52752 p (h_step_12444 (b, y) hq p hp)
    have h_step_1262 : z.val (AuxNs6053.linearMapListDef Φ y.2 (AuxNs6053.auxDef_9070 ξ σ b y.1)) ≠ 0 := fun h => by
      rw [h, map_zero, mul_zero] at hy1
      linarith
    obtain ⟨hD, -, -⟩ := AuxNs6053.telescope Φ z v y.2 _ h_step_43492 h_step_1262
    have h_step_50922 : ∀ p ∈ AuxNs6053.aux_decl_72 Φ y.2 (AuxNs6053.auxDef_9070 ξ σ b y.1), p ∈ S' := fun p hp =>
      Finset.mem_filter.2 ⟨h_step_12444 (b, y) hq p hp, hD p hp⟩
    obtain ⟨L, hL⟩ := AuxNs6053.list_eq_lem_47 _ h_step_50922
    have h_step_9408 : (L.map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum =
        ((AuxNs6053.aux_decl_72 Φ y.2 (AuxNs6053.auxDef_9070 ξ σ b y.1)).map
          fun p => Real.log (v (z.val (Φ.D p.1 p.2 / p.2)))).sum := by
      rw [← hL, List.map_map]
      rfl
    refine ⟨L, ?_, ?_, ?_⟩
    · rw [← List.length_map (f := Subtype.val), hL, AuxNs6053.eq_of_list_lem_58]
      exact Finset.single_le_sum (f := fun p : Fin (r + 1) × (ι' × List (Fin Φ.n)) => p.2.2.length)
        (fun _ _ => Nat.zero_le _) hq
    · rw [h_step_9408]
      have h_step_35219 : (M b h_step_29888 : ℝ) ≤ h_step_55613 := by
        have h1 := Finset.single_le_sum (f := aux_sym_8984) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
        rw [show aux_sym_8984 b = M b h_step_29888 from dif_pos h_step_29888] at h1
        have : M b h_step_29888 ≤ h_step_55613 := by show M b h_step_29888 ≤ 1 + ∑ b, aux_sym_8984 b; omega
        exact_mod_cast this
      have hpos : 0 < (M b h_step_29888 : ℝ) * μ := by
        by_contra h
        push_neg at h
        nlinarith [v.pos h_step_1262]
      have := AuxNs6053.log_aeval_le_of_mvpoly_lem Φ σ hσ z v b (fun l => hbmax l (Finset.mem_univ l)) aux_sym_989 y (h_step_9206 b y.1)
        h_step_43492 hy1
      have aux_sym_5417 : Real.log ((M b h_step_29888 : ℝ) * μ) ≤ Real.log ((h_step_55613 : ℝ) * μ) :=
        Real.log_le_log hpos (mul_le_mul_of_nonneg_right h_step_35219 (by linarith))
      linarith
    · intro hnon
      rw [h_step_9408]
      exact AuxNs6053.log_aeval_le_of_mvpoly_lem Φ σ hσ z v b (fun l => hbmax l (Finset.mem_univ l)) aux_sym_989 y (h_step_9206 b y.1)
        h_step_43492 (hy2 hnon)
  have hinf : ∀ v : InfinitePlace F, ∃ L : List {p // p ∈ S'}, L.length ≤ N ∧
      Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
        (L.map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + Real.log (h_step_55613 * h_step_36900) := fun v =>
    let ⟨L, hL, h1, _⟩ := key v v.1 (fun _ => rfl) h_step_36900 h_step_40470 fun c hc => (hcons F φ).2 v c hc
    ⟨L, hL, h1⟩
  have hfin : ∀ w : FinitePlace F, ∃ L : List {p // p ∈ S'}, L.length ≤ N ∧
      Real.log ((⨆ l, w (z.val (ξ l))) ^ e / ⨆ i, w (z.val (aeval ξ (σ i)))) ≤
        (L.map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum - Real.log (w (R : F)) := by
    intro w
    have h_step_8789 : 0 < w (R : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 hR.ne')
    have hR1 : w (R : F) ≤ 1 := by
      have := (hcons F φ).1 w 1 (Finset.mem_insert_self _ _)
      rwa [map_one, map_one, one_mul] at this
    obtain ⟨L, hL, -, h2⟩ := key w w.1 (fun _ => rfl) (1 / w (R : F)) (by rw [le_div_iff₀ h_step_8789]; linarith)
      (fun c hc => by rw [le_div_iff₀ h_step_8789]; exact (hcons F φ).1 w c hc)
    refine ⟨L, hL, ?_⟩
    have := h2 fun x y => w.add_le x y
    rwa [one_div, Real.log_inv, ← sub_eq_add_neg] at this
  choose AuxStruct291 h_step_20551 using hinf
  choose aux_sym_1288 h_step_47151 using hfin
  let aux_sym_4775 : Option {p // p ∈ S'} → F := fun β => β.elim 1 fun β => z.val (Φ.D β.1.1 β.1.2 / β.1.2)
  let aux_sym_10153 : Option {p // p ∈ S'} → Unit → F := fun β _ => β.elim 1 fun β => z.val β.1.2
  let a : ℕ → InfinitePlace F → Option {p // p ∈ S'} := fun s v => (AuxStruct291 v)[s]?
  let aux_sym_1749 : ℕ → FinitePlace F → Option {p // p ∈ S'} := fun s w => if w ∈ T then (aux_sym_1288 w)[s]? else none
  let fs : ℕ → ℝ := fun s => aux_sym_5167.V.aux_sym_5267 aux_sym_4775 aux_sym_10153 (a s) (aux_sym_1749 s)
  refine ⟨∑ s ∈ Finset.range N, fs s, ⟨fs, fun s _ => ⟨a s, aux_sym_1749 s, rfl⟩, le_rfl⟩, ?_⟩
  have hs : ∀ s, ∑ v : InfinitePlace F, (v.mult : ℝ) *
        (((AuxStruct291 v)[s]?).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 +
      ∑ w ∈ T, ((((aux_sym_1288 w)[s]?).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 -
        (((aux_sym_1288 w)[s]?).map fun _ => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)).getD 0) ≤ fs s := by
    intro s
    simp only [fs, aux_sym_5167.V.aux_sym_5267]
    refine add_le_add (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) ?_
    · congr 1
      cases h : (AuxStruct291 v)[s]? <;> simp [a, aux_sym_4775, h]
    · rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
      · refine Finset.sum_le_sum fun w hw => ?_
        have h_step_52623 := Real.log_natCast_nonneg (Ideal.absNorm w.maximalIdeal.asIdeal)
        cases h : (aux_sym_1288 w)[s]? with
        | none => simp [aux_sym_1749, hw, h, aux_sym_4775, aux_sym_10153]
        | some β =>
          simp only [aux_sym_1749, if_pos hw, h, aux_sym_4775, aux_sym_10153, Option.map_some, Option.getD_some, Option.elim_some]
          split_ifs <;> linarith
      · refine Function.support_subset_iff'.2 fun w hT => ?_
        simp only [aux_sym_1749, if_neg (show w ∉ T from hT)]
        simp only [aux_sym_4775, aux_sym_10153, Option.elim_none, map_one, Real.log_one, ne_eq, not_true_eq_false, exists_const,
          if_false, sub_zero]
  have e1 : ∑ s ∈ Finset.range N, ∑ v : InfinitePlace F, (v.mult : ℝ) *
        (((AuxStruct291 v)[s]?).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 =
      ∑ v : InfinitePlace F, (v.mult : ℝ) *
        ((AuxStruct291 v).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum, AuxNs6053.finset_sum_eq_of_list_lem _ _ (h_step_20551 v).1]
  have e2 : ∑ s ∈ Finset.range N, ∑ w ∈ T,
        ((((aux_sym_1288 w)[s]?).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 -
          (((aux_sym_1288 w)[s]?).map fun _ => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)).getD 0) =
      ∑ w ∈ T, (((aux_sym_1288 w).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum -
        (aux_sym_1288 w).length * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_sub_distrib, AuxNs6053.finset_sum_eq_of_list_lem _ _ (h_step_47151 w).1,
      AuxNs6053.finset_sum_eq_of_list_lem _ _ (h_step_47151 w).1]
    simp
  have h_step_35700 : ∑ v : InfinitePlace F, (v.mult : ℝ) *
        ((AuxStruct291 v).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum +
      ∑ w ∈ T, (((aux_sym_1288 w).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum -
        (aux_sym_1288 w).length * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ ∑ s ∈ Finset.range N, fs s := by
    rw [← e1, ← e2, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ => hs s
  have h_step_5457 : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
    rw [← hd]
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : ∑ v : InfinitePlace F, (v.mult : ℝ) *
        Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) *
        ((AuxStruct291 v).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + d * Real.log (h_step_55613 * h_step_36900) := by
    rw [← h_step_5457, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (h_step_20551 v).2 (Nat.cast_nonneg _)
  have hF : ∑ w ∈ T, (Real.log ((⨆ l, w (z.val (ξ l))) ^ e / ⨆ i, w (z.val (aeval ξ (σ i)))) -
        N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤
      ∑ w ∈ T, (((aux_sym_1288 w).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum -
        (aux_sym_1288 w).length * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) +
      ∑ w ∈ T, -Real.log (w (R : F)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h1 := (h_step_47151 w).2
    have h2 : ((aux_sym_1288 w).length : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
        N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (h_step_47151 w).1) (Real.log_natCast_nonneg _)
    linarith
  have h_step_41954 := AuxNs6053.finrank_log_le_of_place_lem_5 hR T
  rw [hd] at h_step_41954
  have hc0 : 0 ≤ Real.log (h_step_55613 * h_step_36900) + Real.log R := by
    have h1 : (1 : ℝ) ≤ h_step_55613 := by exact_mod_cast (show 1 ≤ h_step_55613 by omega)
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le h1 h_step_40470)
    linarith [Real.log_natCast_nonneg R]
  have aux_sym_9303 := AuxNs3590.log_le_lem_414 F
  have hlast : (d : ℝ) * (Real.log (h_step_55613 * h_step_36900) + Real.log R) ≤
      d * (Real.log (h_step_55613 * h_step_36900) + Real.log R) * (1 + Real.log |(discr F : ℝ)|) :=
    le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg d) hc0) aux_sym_9303
  rw [ht]
  nlinarith [hI, hF, h_step_35700, h_step_41954, hlast]

end AuxNs3019.AuxNs3294
