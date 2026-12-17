module
public import Proofs.NumberField.NumberFieldPlaceMvpoly90
public import Proofs.NumberField.NumberFieldMvpolyMatrix71
public import Proofs.NumberField.NumberFieldMvpolyAlgHomEq3
public import Proofs.NumberField.NumberFieldPlaceMvpolyEqZero6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.aux_sym_6479
  AuxNs1452

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : aux_sym_388 g p)
    (hg : g ≤ g') : aux_sym_388 g' p :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : aux_sym_9536 g y x) (hg : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, aux_sym_6714 hb hg, he⟩

private theorem aux_lem_611 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [AuxStruct13.val, h]

private theorem aux_sym_10227 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {σ : Type} (ξ : σ → K)
    (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    z.val (aeval ξ p) = aeval (fun i => z.val (ξ i)) p := by
  let h_step_40291 : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval h_step_40291 p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval h_step_40291 p).2
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval h_step_40291 p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ h_step_40291) = fun i => z.val (ξ i) := funext fun i => (aux_lem_611 z (hξ i)).symm
  rw [aux_lem_611 z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

private theorem aux_ne_zero_lem_829 {P : Pair} {t : ℕ} {u : Fin t → P.K}
    {I : Fin P.n → Fin t} (h : P.aux_sym_10671 (u ∘ I) ≠ 0) (l : Fin P.n) : u (I l) ≠ 0 := by
  intro h0
  apply h
  unfold Pair.aux_sym_10671
  refine Matrix.det_eq_zero_of_row_eq_zero l fun j => ?_
  simp [h0]

private theorem i_sup_eq_lem_69 {ι : Type} [Finite ι] [Nonempty ι] (v : ι → ℝ) (b : ι)
    (hb : ∀ b', v b' ≤ v b) : ⨆ b', v b' = v b :=
  le_antisymm (ciSup_le hb) (le_ciSup (Finite.bddAbove_range v) b)

theorem aux_lem_15536 : AuxNs1452 := by
  classical
  intro G G' hL hS hC h_step_43910 g P T m k N f hf hD h_step_43326 h_step_34781
  obtain ⟨t, ht, u, hu, hF⟩ := h_step_34781
  have hG := hL.1
  have hP := h_step_43326.1
  have hind : AlgebraicIndependent ℚ (P.x ∘ T) := hP.2.1
  have aux_sym_2965 : AuxNs302 P T (G^[8] g) m k u f := aux_lem_32088 hG hS hD h_step_43326 ht hu
  obtain ⟨j₀, aux_sym_1391⟩ := P.proper
  have hn : P.n ≤ g := by
    have h1 := Fintype.card_le_of_injective T fun a b h => hind.injective (congrArg P.x h)
    simp only [Fintype.card_fin] at h1
    have h2 := hP.1
    have h3 := j₀.pos
    omega
  let e := (Fintype.equivFin {I : Fin P.n → Fin t // P.aux_sym_10671 (u ∘ I) ≠ 0}).symm
  have hcard : Fintype.card {I : Fin P.n → Fin t // P.aux_sym_10671 (u ∘ I) ≠ 0} ≤ t ^ P.n := by
    refine (Fintype.card_subtype_le _).trans ?_
    simp
  obtain ⟨hnR, h_step_35702, h_step_2695, h_step_31993, -⟩ := aux_le_lem_4716 hL hn ht hcard
  have hτ : Fintype.card (auxDef_3148 P T hind).τ ≤ G (G^[8] g) := by
    change Fintype.card (Fin P.n) ≤ _
    have := aux_sym_2965.card
    rw [Fintype.card_fin]
    omega
  obtain ⟨hfin, h_step_35042⟩ := hC (auxDef_3148 P T hind) (G (G^[8] g)) hτ
  change {c : P.K | aux_sym_9536 (G (G^[8] g)) (P.x ∘ T) c}.Finite at hfin
  change {c : P.K | aux_sym_9536 (G (G^[8] g)) (P.x ∘ T) c}.ncard ≤ G (G (G^[8] g)) at h_step_35042
  refine ⟨_, (G (G^[8] g)).factorial, fun a => u ∘ (e a).1, hfin.toFinset, hnR, ⟨?_, ?_⟩,
    fun i => hfin.mem_toFinset.2 (aux_sym_10705 (aux_sym_2965.sec i).1 h_step_31993), Nat.factorial_pos _,
    fun a i => hu _, fun a => (e a).2, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact h_step_35042.trans h_step_35702
  · intro c hc
    exact aux_sym_10705 (hfin.mem_toFinset.1 hc) h_step_2695
  intro F _ _ z h𝒢
  have hz : auxDef_12161 (G (G^[8] g)) (P.x ∘ T) z := fun c hc => h𝒢 c (hfin.mem_toFinset.2 hc)
  have hxA : ∀ b, P.x b ∈ z.A := fun b => aux_mem_lem_1526 z hG hz (aux_sym_2965.coord b).1
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
    exact ⟨i, hi⟩
  have aux_sym_10642 := (aux_ne_zero_lem_179 z hG hz (aux_sym_2965.sec i₀).1 (aux_sym_2965.sec i₀).2 hi₀).2
  have hS : (G (G^[8] g)) ≤ (G (G^[8] g)).factorial := Nat.self_le_factorial _
  have hinf : ∀ w : InfinitePlace F, ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t),
      P.aux_sym_10671 (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧
      ∀ i, w (z.val (f i)) ≤ ((G (G^[8] g)).factorial : ℝ) *
        (w (z.val (P.x b)) ^ k * w (z.val (P.aux_sym_10671 (u ∘ I))) ^ m) := by
    intro w
    obtain ⟨b, I, hI, hb, aux_sym_7917⟩ := ne_zero_of_number_field_lem_3 hG h_step_43910 hind hF aux_sym_2965 z hz w.1
    refine ⟨b, I, hI, hb, fun i => ?_⟩
    obtain ⟨N', h_step_38428, -, hN'⟩ := aux_sym_7917 i
    exact le_of_place_lem_121 w hS h_step_38428
      (mul_nonneg (pow_nonneg (w.1.nonneg _) _) (pow_nonneg (w.1.nonneg _) _)) hN'
  have hfp : ∀ w : FinitePlace F, ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t),
      P.aux_sym_10671 (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧
      (∀ i, w (((G (G^[8] g)).factorial : ℕ) : F) * w (z.val (f i)) ≤
        w (z.val (P.x b)) ^ k * w (z.val (P.aux_sym_10671 (u ∘ I))) ^ m) ∧
      (w (((G (G^[8] g)).factorial : ℕ) : F) = 1 → ¬ AuxNs6103.numberFieldPlaceAevalDef_2 P (fun b => z.val (P.x b)) w →
        ∀ l, w (z.val (u (I l))) = 1) := by
    intro w
    by_cases h :
      w (((G (G^[8] g)).factorial : ℕ) : F) = 1 ∧ ¬ AuxNs6103.numberFieldPlaceAevalDef_2 P (fun b => z.val (P.x b)) w
    · obtain ⟨b, I, hI, hb, hU, aux_sym_7917⟩ := ne_zero_of_number_field_place_lem_4 hG h_step_43910 hind hF aux_sym_2965 z hz w
        (fun N' h0 h1 => eq_of_place_lem_67 w h.1 h0 h1) h.2
      exact ⟨b, I, hI, hb, fun i => by rw [h.1, one_mul]; exact aux_sym_7917 i, fun _ _ => hU⟩
    · obtain ⟨b, I, hI, hb, aux_sym_7917⟩ := ne_zero_of_number_field_lem_3 hG h_step_43910 hind hF aux_sym_2965 z hz w.1
      refine ⟨b, I, hI, hb, fun i => ?_, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
      obtain ⟨N', h_step_38428, h_step_25149, hN'⟩ := aux_sym_7917 i
      exact le_of_place_lem_118 w h_step_38428 h_step_25149 (w.1.nonneg _) hN'
  choose aux_sym_5289 II hJI h_step_32617 hI using hinf
  choose aux_sym_6110 aux_sym_9611 h_step_40867 hbF h_step_9688 h_step_41299 using hfp
  refine ⟨fun h => aux_sym_10642 (by simpa using congrFun h i₀),
    fun a => (aux_ne_zero_lem_179 z hG hz (aux_sym_2965.jac (e a).1 (e a).1).1 (aux_sym_2965.jac (e a).1 (e a).1).2.1
      (e a).2).2,
    fun a i => (aux_ne_zero_lem_179 z hG hz (aux_sym_2965.unit _).1 (aux_sym_2965.unit _).2
      (aux_ne_zero_lem_829 (e a).2 i)).2, ⟨j₀, ?_⟩,
    fun _ w => e.symm ⟨II w, hJI w⟩, fun _ w => e.symm ⟨aux_sym_9611 w, h_step_40867 w⟩, ⟨?_, ?_, ?_⟩⟩
  · have aux_sym_4336 := aux_sym_2965.form j₀ 0
    have h0 : aeval (fun i => P.x i / P.x 0) (P.g j₀) = aeval P.x (P.g j₀) := by simp [P.x_zero]
    rw [h0] at aux_sym_4336
    rw [← aux_sym_10227 z P.x hxA (P.g j₀)]
    exact (aux_ne_zero_lem_179 z hG hz aux_sym_4336.1 aux_sym_4336.2 aux_sym_1391).2
  · intro w i
    have hsup : (⨆ b, w (z.val (P.x b))) = w (z.val (P.x (aux_sym_5289 w))) := i_sup_eq_lem_69 _ _ (h_step_32617 w)
    simp only [Equiv.apply_symm_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsup, mul_assoc]
    exact hI w i
  · intro w i
    have hsup : (⨆ b, w (z.val (P.x b))) = w (z.val (P.x (aux_sym_6110 w))) := i_sup_eq_lem_69 _ _ (hbF w)
    simp only [Equiv.apply_symm_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsup]
    exact h_step_9688 w i
  · intro w hR hM l i
    simp only [Equiv.apply_symm_apply, Function.comp_apply]
    exact h_step_41299 w hR hM i

end aux_sym_5167.AuxNs890
