module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation66
import Proofs.MvPolynomial.MvpolyPolyMatrix104

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 Finset

private lemma aux_le_lem_8148 {a d g e aux_sym_2595 Uc : ℕ} (hΦ : aux_sym_2595 ≤ a * (4 * d + 1) + (2 * g + 1) + g + e)
    (hU : Uc ≤ g * (a * (4 * d + 1)) + g * (2 * g + 1) + g * g + 2 + g) :
    aux_sym_2595 + Uc ≤ (3 * g + 3) * ((a + 2 * g + 2) * (4 * d + 2) + e) + g ^ 2 + 2 := by
  have h1 : (g + 1) * (a * (4 * d + 1)) ≤ (3 * g + 3) * (a * (4 * d + 2)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
  have h2 : (2 * g + 2) * 2 ≤ (2 * g + 2) * (4 * d + 2) := Nat.mul_le_mul_left _ (by omega)
  have h2' : 3 * g ^ 2 + 5 * g + 3 ≤ (3 * g + 3) * ((2 * g + 2) * (4 * d + 2)) := by
    have : (3 * g + 3) * ((2 * g + 2) * 2) ≤ (3 * g + 3) * ((2 * g + 2) * (4 * d + 2)) :=
      Nat.mul_le_mul_left _ h2
    nlinarith
  have h3 : e ≤ (3 * g + 3) * e := Nat.le_mul_of_pos_left _ (by omega)
  have aux_sym_4200 : (3 * g + 3) * ((a + 2 * g + 2) * (4 * d + 2) + e) = (3 * g + 3) * (a * (4 * d + 2)) +
      (3 * g + 3) * ((2 * g + 2) * (4 * d + 2)) + (3 * g + 3) * e := by ring
  have hsum : aux_sym_2595 + Uc ≤ (g + 1) * (a * (4 * d + 1)) + (3 * g ^ 2 + 5 * g + 3) + e := by
    have : (g + 1) * (a * (4 * d + 1)) = g * (a * (4 * d + 1)) + a * (4 * d + 1) := by ring
    have : g * (2 * g + 1) + g * g = 3 * g ^ 2 + g := by ring
    omega
  omega

open AuxNs4159 in
public theorem aux_lem_3774 : auxDef_12508 := by
  unfold auxDef_12508 auxDef_9056 auxDef_2310
  intro hInv h_step_3627 h_step_37730 aux_sym_5794 h_step_13141 h_step_47995 h_step_29150 hPow h_step_51813 h_step_10607 h_step_13557 h_step_51468 h_step_5813
  intro hPG h_step_7509 h_step_27164 h_step_36498 h_step_266 h_step_43054 h_step_49295 h_step_21301 h_step_39906 aux_sym_1388 G G' h_step_51950 h_step_10557 h_step_8171 h_step_55588 hFH h_step_52281 h_step_36959
  unfold numberFieldPolyFinsetDef_4
  intro F K _ _ _ _ 𝓑 P₀ y g k H₀ H q M _ _ P j h_step_40194 hH hq h_step_48028 hIdx hM
  classical
  have h_step_43485 : AuxNs302 𝓑 P₀ y g H := aux_lem_20031 h_step_40194 hH
  have h_step_48755 : aux_sym_8606 G := h_step_51950.1
  obtain ⟨hlt, -, -, -, -, -⟩ := h_step_27164 G h_step_48755
  obtain ⟨aux_sym_4373⟩ := h_step_36498 F K h_step_40194.aux_sym_5632 𝓑.D (𝓑.AuxNs73 ⊕ Empty)
  obtain ⟨aux_sym_5690, h_step_45960⟩ := h_step_266 F K 𝓑.D (𝓑.AuxNs73 ⊕ Empty) aux_sym_4373 (Sum.elim q Empty.elim) (by
    rintro (b | e) f hf
    · exact (hq b).1 f hf
    · exact e.elim)
  set k' : ℕ := 2 ^ Fintype.card 𝓑.AuxNs73 * (k + 1) - 1 with hk'
  set D₀ : ℕ := G (g + k') with h_step_19176
  set D₁ : ℕ := G (g + D₀) with h_step_41229
  have h_step_55163 : 1 ≤ D₀ := Nat.one_le_iff_ne_zero.2 (by
    have := hlt (g + k'); omega)
  have h_step_21670 : AuxNs3886 ⊥ (D₁.factorial ^ 2) (mvpolyFinsetCardDef_12 aux_sym_4373 aux_sym_5690 D₀ D₁) :=
    h_step_29150 h_step_43054 G h_step_55588 F K 𝓑 P₀ y g D₀ H q aux_sym_4373 aux_sym_5690 h_step_43485 hq h_step_48028 h_step_45960 h_step_55163
  obtain ⟨Γ, h_step_33822, h_step_14017, h_step_45766⟩ := h_step_52281 F K 𝓑 P₀ y g H q aux_sym_4373 aux_sym_5690 h_step_43485 hq h_step_48028 h_step_45960
  obtain ⟨e₀, he₀, D, h_step_31271, h_step_44044, hφ⟩ :=
    h_step_37730 aux_sym_5794 h_step_43054 G h_step_55588 F K 𝓑 P₀ y g D₀ H q aux_sym_4373 aux_sym_5690 h_step_43485 hq h_step_48028 h_step_45960 hIdx h_step_55163
  set aux_sym_9083 : MvPolynomial 𝓑.AuxNs73 F := auxDef_13650 aux_sym_5690 (mvpolyDef_171 aux_sym_4373 e₀ D) with h_step_13707
  set φ : K := MvPolynomial.aeval 𝓑.s aux_sym_9083 with h_step_6776
  set p : ℕ := D₁.factorial ^ 2 / D ^ 2 with hp
  have h_step_19598 : 1 ≤ D := h_step_55163.trans h_step_31271
  have h_step_5827 : D ^ 2 * p = D₁.factorial ^ 2 :=
    Nat.mul_div_cancel' (pow_dvd_pow_of_dvd (Nat.dvd_factorial h_step_19598 h_step_44044) 2)
  have h_step_40869 : aux_sym_9083.IsHomogeneous (D ^ 2) := of_mvpoly_lem_439 aux_sym_5690 ((h_step_43054 F K 𝓑 Empty aux_sym_4373).2 e₀ D).1
  have h_step_53879 : aux_sym_9083 ^ p ∈ mvpolyFinsetCardDef_12 aux_sym_4373 aux_sym_5690 D₀ D₁ := by
    unfold mvpolyFinsetCardDef_12
    exact Finset.mem_image.2 ⟨(e₀, D), Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le he₀),
      Finset.mem_Icc.2 ⟨h_step_31271, h_step_44044⟩⟩, rfl⟩
  obtain ⟨h_step_8474, h_step_40251, h_step_16445, h_step_420⟩ :=
    h_step_5813 aux_sym_5794 h_step_43054 G G' h_step_51950 h_step_10557 F K 𝓑 P₀ y g H q aux_sym_4373 aux_sym_5690 h_step_43485 hq h_step_48028 h_step_45960
  set L : ℕ := 4 * D₁ with hL
  set g'' : ℕ := D₁.factorial ^ 2 + (g + 1) * (D₁ + 1) + 2 * g +
    D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) with h_step_55590
  set aux_sym_9989 : ℕ := G g'' with h_step_8977
  set N : ℕ := 2 ^ aux_sym_9989 * L.factorial ^ aux_sym_9989 with hN
  have h_step_19653 : Fintype.card 𝓑.AuxNs73 ≤ g := h_step_40194.card_le
  obtain ⟨aux_sym_9577, aux_sym_10729, aux_sym_7296, aux_sym_1455, aux_sym_6115, aux_sym_6350⟩ := aux_sym_3816 h_step_27164 h_step_51950 g k (Fintype.card 𝓑.AuxNs73) h_step_19653
  have h_step_32802 : G (g + D₁) + 2 * g + 1 ≤ G' (g + k) := aux_sym_1455
  have h_step_8519 : 0 ≤ H := by
    obtain ⟨b₀⟩ := hIdx
    exact (aux_le_lem_684 _).trans ((hq b₀).2.2 𝓑.t (Or.inl rfl)).2
  have h_step_17843 : (mvpolyFinsetCardDef_12 aux_sym_4373 aux_sym_5690 D₀ D₁).card ≤ (g + 1) * (D₁ + 1) := by
    unfold mvpolyFinsetCardDef_12
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range, Nat.card_Icc]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hg1 : D₁.factorial ^ 2 + (mvpolyFinsetCardDef_12 aux_sym_4373 aux_sym_5690 D₀ D₁).card + Fintype.card 𝓑.AuxNs73 ≤ g'' := by
    rw [h_step_55590]; omega
  have hg2 : D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) ≤ g'' := by rw [h_step_55590]; omega
  have hMg : Fintype.card M + Fintype.card 𝓑.AuxNs73 ≤ g'' := by rw [h_step_55590]; omega
  have h_step_36978 : (k' : ℝ) + 1 = 2 ^ Fintype.card 𝓑.AuxNs73 * ((k : ℝ) + 1) := by
    have h1 : 1 ≤ 2 ^ Fintype.card 𝓑.AuxNs73 * (k + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [hk']; push_cast [Nat.cast_sub h1]; ring
  have hkk' : k ≤ k' := by
    rw [hk']
    have : k + 1 ≤ 2 ^ Fintype.card 𝓑.AuxNs73 * (k + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  set h_step_40704 : Finset K := (Γ ×ˢ Finset.range (L + 1)).image fun aux_sym_4243 => 𝓑.D^[aux_sym_4243.2] aux_sym_4243.1 with h_step_42656
  set cs : Finset F := Finset.univ.image (fun b => aux_sym_42 (q b) 𝓑.t) ∪
    (Finset.range (Fintype.card 𝓑.AuxNs73 + 1)).image (fun e : ℕ => (e : F)) with hcs
  set aux_sym_9788 : Finset K := cs.image fun c => 𝓑.t - algebraMap F K c with hTs
  have h_step_18644 : (0 : F) ∈ cs := Finset.mem_union_right _ (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), by simp⟩)
  set aux_sym_8737 : Finset K := aux_sym_9083.support.image fun β => algebraMap F K (aux_sym_9083.coeff β) with hCs
  set h_step_45024 : Finset K := h_step_40704 ∪ aux_sym_9788 ∪ Finset.univ.image 𝓑.s ∪ aux_sym_8737 with h_step_47923
  set Φ : Fin h_step_45024.card → K := fun f => (h_step_45024.equivFin.symm f : K) with hΦ
  have h_step_20402 : ∀ f, f ∈ h_step_45024 → ∃ f', Φ f' = f := fun f hf => ⟨h_step_45024.equivFin ⟨f, hf⟩, by simp [hΦ]⟩
  have h_step_10032 : ∀ f', Φ f' ∈ h_step_45024 := fun f' => (h_step_45024.equivFin.symm f').2
  set hh : M → P.L := fun i => P.x (.inr i) φ ^ p with h_step_28323
  set aux_sym_4540 : Finset P.L := (Finset.univ ×ˢ h_step_40704.filter (· ≠ 0)).image fun aux_sym_1824 => P.x (.inr aux_sym_1824.1) aux_sym_1824.2
  set aux_sym_9513 : Finset P.L := (Finset.univ ×ˢ aux_sym_9788).image fun aux_sym_1824 => P.x (.inr aux_sym_1824.1) aux_sym_1824.2
  set aux_sym_8256 : Finset P.L := ((Finset.univ : Finset (M × M)).filter fun aux_sym_3428 => aux_sym_3428.1 ≠ aux_sym_3428.2).image
    fun aux_sym_3428 => P.x (.inr aux_sym_3428.1) 𝓑.t - P.x (.inr aux_sym_3428.2) 𝓑.t
  set h_step_42745 : P.L := (Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b)).det with h_step_53626
  set 𝒰 : Finset P.L := aux_sym_4540 ∪ aux_sym_9513 ∪ aux_sym_8256 ∪ {h_step_42745, 1} ∪ Finset.univ.image hh with h𝒰
  set Ξ : M → Finset P.L := fun i =>
    ((Γ ×ˢ Finset.range L).filter fun aux_sym_4243 => 𝓑.D^[aux_sym_4243.2 + 1] aux_sym_4243.1 ≠ 0).image
      (fun aux_sym_4243 => P.x (.inr i) (𝓑.D^[aux_sym_4243.2] aux_sym_4243.1)) ∪ aux_sym_9788.image (P.x (.inr i)) with h_step_53136
  refine ⟨h_step_45024.card, Φ, Γ, 𝒰, h_step_8474, Ξ, hh, D₁.factorial ^ 2, N, ∅, ?_, ?_, ?_, ?_, ?_, h_step_40251, h_step_16445, ?_, ?_,
    by positivity, by positivity, ?_, by simp, ?_⟩
  ·
    have h_step_31841 : (3 * g + 3) * ((G g + 2 * g + 2) * (4 * D₁ + 2) + (D₁ ^ 2 + 1) ^ g) + g ^ 2 + 2 ≤ G' (g + k) := aux_sym_10729
    have h_step_21610 : h_step_40704.card ≤ G g * (4 * D₁ + 1) := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_range]
      exact Nat.mul_le_mul h_step_33822 (by rw [hL])
    have h_step_33281 : cs.card ≤ 2 * g + 1 := by
      refine (Finset.card_union_le _ _).trans ?_
      have h1 : (Finset.univ.image fun b => aux_sym_42 (q b) 𝓑.t).card ≤ g :=
        Finset.card_image_le.trans (by simpa using h_step_19653)
      have h2 : ((Finset.range (Fintype.card 𝓑.AuxNs73 + 1)).image fun e : ℕ => (e : F)).card ≤ g + 1 :=
        Finset.card_image_le.trans (by simpa using h_step_19653)
      omega
    have h_step_25079 : aux_sym_9788.card ≤ 2 * g + 1 := Finset.card_image_le.trans h_step_33281
    have aux_sym_9897 : (Finset.univ.image 𝓑.s).card ≤ g := Finset.card_image_le.trans (by simpa using h_step_19653)
    have h_step_4696 : aux_sym_8737.card ≤ (D₁ ^ 2 + 1) ^ g := by
      refine Finset.card_image_le.trans ((card_le_of_mvpoly_lem_18 h_step_40869).trans ?_)
      exact (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.pow_le_pow_left h_step_44044 2) 1) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) h_step_19653)
    have h_step_7858 : h_step_45024.card ≤ G g * (4 * D₁ + 1) + (2 * g + 1) + g + (D₁ ^ 2 + 1) ^ g := by
      rw [h_step_47923]
      have := Finset.card_union_le (h_step_40704 ∪ aux_sym_9788 ∪ Finset.univ.image 𝓑.s) aux_sym_8737
      have := Finset.card_union_le (h_step_40704 ∪ aux_sym_9788) (Finset.univ.image 𝓑.s)
      have := Finset.card_union_le h_step_40704 aux_sym_9788
      omega
    have hUc : 𝒰.card ≤ g * (G g * (4 * D₁ + 1)) + g * (2 * g + 1) + g * g + 2 + g := by
      have e1 : aux_sym_4540.card ≤ g * (G g * (4 * D₁ + 1)) := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_univ]
        exact Nat.mul_le_mul hM ((Finset.card_filter_le _ _).trans h_step_21610)
      have e2 : aux_sym_9513.card ≤ g * (2 * g + 1) := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_univ]
        exact Nat.mul_le_mul hM h_step_25079
      have aux_sym_7858 : aux_sym_8256.card ≤ g * g := by
        refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
        rw [Finset.card_univ, Fintype.card_prod]
        exact Nat.mul_le_mul hM hM
      have aux_sym_755 : ({h_step_42745, 1} : Finset P.L).card ≤ 2 := Finset.card_le_two
      have aux_sym_6595 : (Finset.univ.image hh).card ≤ g := Finset.card_image_le.trans (by simpa using hM)
      rw [h𝒰]
      have := Finset.card_union_le (aux_sym_4540 ∪ aux_sym_9513 ∪ aux_sym_8256 ∪ {h_step_42745, 1}) (Finset.univ.image hh)
      have := Finset.card_union_le (aux_sym_4540 ∪ aux_sym_9513 ∪ aux_sym_8256) {h_step_42745, 1}
      have := Finset.card_union_le (aux_sym_4540 ∪ aux_sym_9513) aux_sym_8256
      have := Finset.card_union_le aux_sym_4540 aux_sym_9513
      omega
    exact (aux_le_lem_8148 h_step_7858 hUc).trans h_step_31841
  ·
    intro f'
    have hf := h_step_10032 f'
    generalize Φ f' = f at hf ⊢
    have h_step_34169 : 2 * g + 1 ≤ G' (g + k) := by omega
    have h_step_41258 : (1 : ℝ) ≤ G' (g + k) := by exact_mod_cast (by omega : 1 ≤ G' (g + k))
    have h_step_6452 : ∀ {a : ℝ}, a ≤ H → a ≤ (G' (g + k) : ℝ) * (1 + H) := fun ha => aux_le_lem_3398 ha h_step_8519 h_step_41258
    simp only [h_step_47923, Finset.mem_union] at hf
    rcases hf with ((hf | hf) | hf) | hf
    ·
      obtain ⟨⟨f₀, m⟩, hfm, rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨hf₀, hm⟩ := Finset.mem_product.1 hfm
      rw [Finset.mem_range] at hm
      have h_step_47354 : g ≤ G g := (hlt g).le
      have aux_sym_4939 : (1 : ℝ) ≤ G g := by exact_mod_cast (by have := hlt g; omega : 1 ≤ G g)
      have aux_sym_8921 : auxDef_682 P₀ (G g) := ⟨h_step_40194.degree.1.trans h_step_47354, fun i => (h_step_40194.degree.2 i).trans h_step_47354⟩
      have h_step_43670 : aux_decl_136 P₀ ≤ G g * (1 + H) := aux_le_lem_3398 (h_step_40194.height_le.trans hH) h_step_8519 aux_sym_4939
      have hR := h_step_3627 hInv F K P₀ 𝓑.t y f₀ 𝓑.D (G g) (G g * (1 + H)) h_step_40194.model 𝓑.fld_969 aux_sym_8921 h_step_43670
        (h_step_14017 f₀ hf₀) m
      simp only at hR
      set R : ℕ := auxDef_9090^[4] (G g + 1) with h_step_40938
      have hm' : m + 1 ≤ 4 * D₁ + 1 := by rw [hL] at hm; omega
      have aux_sym_4104 : R * (4 * D₁ + 1) * (G g + 4 * D₁ + 2) ≤ G' (g + k) := aux_sym_7296
      have aux_sym_2965 : R * (m + 1) ≤ G' (g + k) := by
        calc R * (m + 1) ≤ R * (4 * D₁ + 1) * 1 := by rw [mul_one]; exact Nat.mul_le_mul_left _ hm'
          _ ≤ R * (4 * D₁ + 1) * (G g + 4 * D₁ + 2) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ _ := aux_sym_4104
      exact aux_lem_21971 hR aux_sym_2965 (log_le_lem_705 h_step_8519 hm' aux_sym_4104)
    ·
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hf
      have h_step_39626 : ht c ≤ H ⊔ (g : ℝ) := by
        rcases Finset.mem_union.1 hc with hc | hc
        · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hc
          exact le_sup_of_le_left ((hq b).2.2 𝓑.t (Or.inl rfl)).2
        · obtain ⟨e', aux_sym_7719, rfl⟩ := Finset.mem_image.1 hc
          rw [Finset.mem_range] at aux_sym_7719
          refine le_sup_of_le_right ((aux_le_lem_4975 e').trans ?_)
          exact_mod_cast (by omega : e' ≤ g)
      refine aux_lem_21971 (alg_hom_of_number_field_lem_6 𝓑.t y c h_step_39626) (by omega) ?_
      refine sup_le (h_step_6452 le_rfl) ?_
      exact aux_le_lem_9935 (by exact_mod_cast (by omega : g ≤ G' (g + k))) (Nat.cast_nonneg _) h_step_8519
    ·
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hf
      have h1 := of_number_field_lem_43 h_step_8519 (h_step_43485.basis a.1).2 (a.2 : ℕ)
      have aux_sym_2090 : (a.2 : ℕ) ≤ g := by
        have := a.2.2; have := h_step_40194.aux_sym_1636 a.1; omega
      exact aux_lem_21971 h1 (by omega) (h_step_6452 le_rfl)
    ·
      obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hf
      have hβ := hFH F K 𝓑 P₀ y g H q aux_sym_4373 aux_sym_5690 h_step_43485 hq h_step_48028 h_step_45960 e₀ he₀ D β
      refine aux_lem_21971 (aux_lem_23897 𝓑.t y _ hβ) (Nat.zero_le _) ?_
      have h_step_21301 : G (g + D) ≤ G' (g + k) := (h_step_48755.1 (by omega : g + D ≤ g + D₁)).trans (by omega)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_21301) (by linarith)
  · exact h_step_33822.trans aux_sym_6350
  · intro f hf
    refine ⟨h_step_20402 f ?_, aux_lem_21971 (h_step_14017 f hf) aux_sym_6350 ?_⟩
    · simp only [h_step_47923, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(f, 0), Finset.mem_product.2
        ⟨hf, Finset.mem_range.2 (Nat.succ_pos _)⟩, rfl⟩)))
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_6350) (by linarith)
  ·
    have h_step_39179 : AuxNs3435 := aux_lem_4960
    have h_step_41258 : 1 ≤ G' (g + k) := by omega
    have h_step_14310 : D₁.factorial ^ 2 * (1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g) + g * (g + 1) + 2 ≤ G' (g + k) := aux_sym_6115
    set W : M × Fin h_step_45024.card → P.L := fun p => P.x (.inr p.1) (Φ p.2) with h_step_33335
    have hW : ∀ i f (hf : f ∈ h_step_45024), W (i, h_step_45024.equivFin ⟨f, hf⟩) = P.x (.inr i) f := fun i f hf => by
      simp [h_step_33335, hΦ]
    have hinj : ∀ i, Function.Injective (P.x (.inr i)) := fun i => (P.x (.inr i)).toRingHom.injective
    have h_step_18435 : ∀ i f (hf : f ∈ h_step_45024), f ≠ 0 → P.x (.inr i) f ≠ 0 ∧
        AuxNs6360 (G' (g + k)) W (P.x (.inr i) f) := fun i f hf aux_sym_706 => by
      refine ⟨(map_ne_zero_iff _ (hinj i)).2 aux_sym_706, ?_⟩
      have h := mvpoly_aeval_lem_49 W (MvPolynomial.X (i, h_step_45024.equivFin ⟨f, hf⟩))
        ((h_step_39179 _ Empty 1 0 0 0).2.2.1 (i, h_step_45024.equivFin ⟨f, hf⟩))
      rw [MvPolynomial.aeval_X, hW] at h
      exact aux_lem_27346 h h_step_41258
    have aux_sym_9449 : 𝓑.t - algebraMap F K 0 ∈ h_step_45024 := by
      simp only [h_step_47923, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨0, h_step_18644, rfl⟩)))
    intro u hu
    simp only [h𝒰, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with ((((hu | hu) | hu) | hu | hu) | hu)
    · obtain ⟨⟨i, f⟩, hif, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨-, hf⟩ := Finset.mem_product.1 hif
      obtain ⟨hf, aux_sym_706⟩ := Finset.mem_filter.1 hf
      exact h_step_18435 i f (by simp only [h_step_47923, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl hf))) aux_sym_706
    · obtain ⟨⟨i, f⟩, hif, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨-, hf⟩ := Finset.mem_product.1 hif
      refine h_step_18435 i f (by simp only [h_step_47923, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr hf))) ?_
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hf
      refine sub_ne_zero.2 fun h => 𝓑.transcendental ?_
      rw [h]; exact isAlgebraic_algebraMap c
    · obtain ⟨⟨i, l⟩, aux_sym_5033, rfl⟩ := Finset.mem_image.1 hu
      have h_step_4756 : i ≠ l := (Finset.mem_filter.1 aux_sym_5033).2
      refine ⟨aux_ne_zero_lem_1181 h_step_21301 𝓑 P (fun h => h_step_4756 (Sum.inr_injective h)), ?_⟩
      have hb := (h_step_39179 (M × Fin h_step_45024.card) Empty 1 1 (MvPolynomial.X (i, h_step_45024.equivFin ⟨_, aux_sym_9449⟩))
        (-MvPolynomial.X (l, h_step_45024.equivFin ⟨_, aux_sym_9449⟩))).2.2.2.2.2.1 ((h_step_39179 _ Empty 1 0 0 0).2.2.1 _)
        ((h_step_39179 _ Empty 1 1 (MvPolynomial.X (l, h_step_45024.equivFin ⟨_, aux_sym_9449⟩)) 0).2.2.2.2.1
          ((h_step_39179 _ Empty 1 0 0 0).2.2.1 _))
      have h := aux_lem_27346 (mvpoly_aeval_lem_49 W _ hb) (by omega : 1 + 1 ≤ G' (g + k))
      rw [map_add, map_neg, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hW, hW, ← sub_eq_add_neg,
        map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, map_zero, sub_zero, sub_zero] at h
      exact h
    · rw [hu]
      refine ⟨matrix_det_ne_zero_lem_8 h_step_21301 h_step_49295 𝓑 P j, ?_⟩
      have hs : ∀ b, 𝓑.s b ∈ h_step_45024 := fun b => by simp [h_step_47923]
      have hb := (h_step_39179 (M × Fin h_step_45024.card) 𝓑.AuxNs73 1 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Matrix.of fun b c => MvPolynomial.X (j c, h_step_45024.equivFin ⟨_, hs b⟩))
        (fun b c => (h_step_39179 _ Empty 1 0 0 0).2.2.1 _)
      have h := aux_lem_27346 (g' := G' (g + k)) (mvpoly_aeval_lem_49 W _ hb) (by
        have : Fintype.card 𝓑.AuxNs73 * (1 + Fintype.card 𝓑.AuxNs73) ≤ g * (g + 1) := by
          rw [add_comm 1]; exact Nat.mul_le_mul h_step_19653 (by omega)
        omega)
      have he : (Matrix.of fun b c => MvPolynomial.X (j c, h_step_45024.equivFin ⟨_, hs b⟩)).map
          (MvPolynomial.aeval (R := ℤ) W) = Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b) := by
        ext b c; simp [hW]
      rw [AlgHom.map_det, AlgHom.mapMatrix_apply, he] at h
      exact h
    · rw [hu]
      refine ⟨one_ne_zero, ?_⟩
      have hb := (h_step_39179 (M × Fin h_step_45024.card) Empty 0 0 0 0).2.2.2.1 1 (by simp)
      have h := aux_lem_27346 (g' := G' (g + k)) (mvpoly_aeval_lem_49 W _ hb) (Nat.zero_le _)
      simpa using h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      refine ⟨pow_ne_zero _ ((map_ne_zero_iff _ (hinj i)).2 hφ), ?_⟩
      obtain ⟨a₀⟩ := hIdx
      have hs : ∀ b, 𝓑.s b ∈ h_step_45024 := fun b => by simp [h_step_47923]
      have aux_sym_7610 : ∀ β ∈ aux_sym_9083.support, algebraMap F K (aux_sym_9083.coeff β) ∈ h_step_45024 := fun β hβ => by
        simp only [h_step_47923, Finset.mem_union]; exact Or.inr (Finset.mem_image.2 ⟨β, hβ, rfl⟩)
      let aux_sym_5407 : (𝓑.AuxNs73 →₀ ℕ) → M × Fin h_step_45024.card := fun β =>
        if h : β ∈ aux_sym_9083.support then (i, h_step_45024.equivFin ⟨_, aux_sym_7610 β h⟩) else (i, h_step_45024.equivFin ⟨_, hs a₀⟩)
      have h := mvpoly_card_of_alg_hom_lem h_step_39179 (P.x (.inr i)) 𝓑.s aux_sym_9083 h_step_40869 W (fun a => (i, h_step_45024.equivFin ⟨_, hs a⟩)) aux_sym_5407
        (fun a => hW i _ _) (fun β hβ => by simp only [aux_sym_5407, dif_pos hβ]; exact hW i _ _) p
      refine aux_lem_27346 h ?_
      have hp1 : p ≤ D₁.factorial ^ 2 := Nat.div_le_self _ _
      have aux_sym_8433 : D ^ 2 ≤ D₁ ^ 2 := Nat.pow_le_pow_left h_step_44044 2
      have aux_sym_5406 : (D ^ 2 + 1) ^ Fintype.card 𝓑.AuxNs73 ≤ (D₁ ^ 2 + 1) ^ g :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) h_step_19653)
      have hcd : Fintype.card 𝓑.AuxNs73 * D ^ 2 ≤ g * D₁ ^ 2 := Nat.mul_le_mul h_step_19653 aux_sym_8433
      calc p * (1 + Fintype.card 𝓑.AuxNs73 * D ^ 2 + (D ^ 2 + 1) ^ Fintype.card 𝓑.AuxNs73)
          ≤ D₁.factorial ^ 2 * (1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g) := Nat.mul_le_mul hp1 (by omega)
        _ ≤ G' (g + k) := by omega
  ·
    intro i u hu
    simp only [h_step_53136, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hu
    rcases hu with ⟨⟨f, m⟩, ⟨⟨hf, hm⟩, hm1⟩, rfl⟩ | ⟨f, hf, rfl⟩
    · have hm0 : 𝓑.D^[m] f ≠ 0 := fun h0 => hm1 (by rw [Function.iterate_succ_apply', h0, map_zero])
      have hmem : ∀ m', m' ≤ L → 𝓑.D^[m'] f ≠ 0 → P.x (.inr i) (𝓑.D^[m'] f) ∈ 𝒰 := fun m' hm' h0 => by
        have aux_sym_7472 : (i, 𝓑.D^[m'] f) ∈ (Finset.univ ×ˢ h_step_40704.filter (· ≠ 0)) :=
          Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_image.2
            ⟨(f, m'), Finset.mem_product.2 ⟨hf, Finset.mem_range.2 (by omega)⟩, rfl⟩, h0⟩⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨_, aux_sym_7472, rfl⟩))))
      refine ⟨hmem m hm.le hm0, ?_, aux_mem_lem_1250 P _ _⟩
      simp only [P.fld_2950, ↓reduceIte]
      rw [← Function.iterate_succ_apply' 𝓑.D m f]
      exact hmem (m + 1) hm hm1
    · have aux_sym_3777 : P.x (.inr i) f ∈ 𝒰 := by
        have aux_sym_7472 : (i, f) ∈ (Finset.univ ×ˢ aux_sym_9788) := Finset.mem_product.2 ⟨Finset.mem_univ _, hf⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨_, aux_sym_7472, rfl⟩))))
      refine ⟨aux_sym_3777, ?_, aux_mem_lem_1250 P _ _⟩
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hf
      simp only [P.fld_2950, ↓reduceIte, map_sub, 𝓑.fld_969, Derivation.map_algebraMap, sub_zero, map_one]
      simp [h𝒰]
  · intro i; simp [h𝒰]
  · exact aux_sym_9577
  ·
    intro x z hx hz hU
    haveI : Nonempty M := ⟨j (Classical.arbitrary _)⟩
    have h_step_36718 : ∀ i, ∀ f ∈ h_step_45024, f ∈ (x i).1 := fun i f hf => by
      obtain ⟨f', rfl⟩ := h_step_20402 f hf; exact (hx i).2.2 f'
    have hsx : ∀ i a, 𝓑.s a ∈ (x i).1 := fun i a =>
      h_step_36718 i _ (by simp [h_step_47923])
    have hstab : ∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1 := fun i => (hx i).2.1.1
    have h_step_7558 : ∀ i f, f ∈ (x i).1 → P.x (.inr i) f ∈ 𝒰 → aux_sym_42 (x i) f ≠ 0 := fun i f hf hu => by
      have h := hz.mem (.inr i) f hf
      simp only [Sum.elim_inr] at h
      rw [← h.2]; exact hU _ hu
    have aux_sym_6395 : (Matrix.of fun b c => aux_sym_42 (x (j c)) (𝓑.s b)).det ≠ 0 := by
      have hm : ∀ b c, (Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b)) b c ∈ z.A := fun b c => by
        have h := hz.mem (.inr (j c)) _ (hsx (j c) b)
        simp only [Sum.elim_inr] at h
        exact h.1
      have hd := hU h_step_42745 (by simp [h𝒰])
      rw [h_step_53626, (det_eq_of_matrix_lem_29 z _ hm).2] at hd
      convert hd using 2
      ext b c
      have h := hz.mem (.inr (j c)) _ (hsx (j c) b)
      simp only [Sum.elim_inr] at h
      simp [h.2]
    have h_step_13255 : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ) (ν : ℝ), (∀ i, ∀ f ∈ Γ, w (aux_sym_42 (x i) f) ≤ ν) →
        (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) → (∀ i, 0 < μ i) →
        ∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ w (aux_sym_42 (x i) f) ≤ ν ∧ ∀ m < 4 * D₁, 𝓑.D^[m] f ≠ 0 →
          aux_sym_42 (x i) (𝓑.D^[m] f) ≠ 0 ∧
            w (aux_sym_42 (x i) (𝓑.D^[m + 1] f) / aux_sym_42 (x i) (𝓑.D^[m] f)) ≤ μ i := by
      intro w μ ν hΛ h_step_52590 hμ i f hf
      have h_step_9062 : ∀ m ≤ L, 𝓑.D^[m] f ∈ h_step_45024 := fun m hm => by
        simp only [h_step_47923, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(f, m), Finset.mem_product.2
          ⟨hf, Finset.mem_range.2 (Nat.lt_succ_of_le hm)⟩, rfl⟩)))
      refine ⟨h_step_36718 i f (by simpa using h_step_9062 0 (Nat.zero_le _)), hΛ i f hf, fun m hm hm0 => ?_⟩
      have hmem : 𝓑.D^[m] f ∈ (x i).1 := h_step_36718 i _ (h_step_9062 m hm.le)
      have aux_sym_8118 : P.x (.inr i) (𝓑.D^[m] f) ∈ 𝒰 := by
        have aux_sym_7472 : (i, 𝓑.D^[m] f) ∈ (Finset.univ ×ˢ h_step_40704.filter (· ≠ 0)) :=
          Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_image.2
            ⟨(f, m), Finset.mem_product.2 ⟨hf, Finset.mem_range.2 (by omega)⟩, rfl⟩, hm0⟩⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨_, aux_sym_7472, rfl⟩))))
      have aux_sym_8036 : aux_sym_42 (x i) (𝓑.D^[m] f) ≠ 0 := h_step_7558 i _ hmem aux_sym_8118
      refine ⟨aux_sym_8036, ?_⟩
      by_cases h1 : 𝓑.D^[m + 1] f = 0
      · have : aux_sym_42 (x i) (𝓑.D^[m + 1] f) = 0 := by
          rw [h1]
          have h0 := ((aux_sym_5794 F K).1 (x i)).choose_spec.2.1 0
          simpa using h0
        rw [this, zero_div, map_zero]; exact (hμ i).le
      · have hu : P.x (.inr i) (𝓑.D^[m] f) ∈ Ξ i := by
          simp only [h_step_53136, Finset.mem_union]
          exact Or.inl (Finset.mem_image.2 ⟨(f, m), Finset.mem_filter.2
            ⟨Finset.mem_product.2 ⟨hf, Finset.mem_range.2 hm⟩, h1⟩, rfl⟩)
        have := h_step_52590 i _ hu
        rwa [eq_of_number_field_lem_70 hz i hmem (hstab i _ hmem) aux_sym_8036, ← Function.iterate_succ_apply' 𝓑.D m f] at this
    have aux_sym_3753 : ∀ i, aux_sym_42 (x i) 1 = 1 := fun i => by
      have h1 := ((aux_sym_5794 F K).1 (x i)).choose_spec.2.1 1
      simpa using h1
    have hTs : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
        (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
        ∀ i (c : F), c ∈ cs → aux_sym_42 (x i) 𝓑.t ≠ c ∧ w (aux_sym_42 (x i) 𝓑.t - c)⁻¹ ≤ μ i := by
      intro w μ h_step_52590 i c hc
      have h_step_51829 : 𝓑.t - algebraMap F K c ∈ aux_sym_9788 := Finset.mem_image.2 ⟨c, hc, rfl⟩
      have hmem : 𝓑.t - algebraMap F K c ∈ (x i).1 := h_step_36718 i _ (by
        simp only [h_step_47923, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr h_step_51829)))
      have h_step_28402 : aux_sym_42 (x i) (𝓑.t - algebraMap F K c) = aux_sym_42 (x i) 𝓑.t - c := by
        obtain ⟨ψ, hψ, hc', -⟩ := (aux_sym_5794 F K).1 (x i)
        have ht : 𝓑.t ∈ (x i).1 := ((hx i).2.1.2.2 𝓑.t (Or.inl rfl)).1
        have aux_sym_7610 : algebraMap F K c ∈ (x i).1 := (x i).2.1 c
        have e := hψ (⟨_, ht⟩ - ⟨_, aux_sym_7610⟩)
        rw [map_sub, hψ, hψ, hc'] at e
        exact e.symm
      have aux_sym_3777 : P.x (.inr i) (𝓑.t - algebraMap F K c) ∈ 𝒰 := by
        have aux_sym_7472 : (i, 𝓑.t - algebraMap F K c) ∈ (Finset.univ ×ˢ aux_sym_9788) :=
          Finset.mem_product.2 ⟨Finset.mem_univ _, h_step_51829⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨_, aux_sym_7472, rfl⟩))))
      have aux_sym_8036 := h_step_7558 i _ hmem aux_sym_3777
      have hne' := aux_sym_8036
      rw [h_step_28402] at hne'
      refine ⟨sub_ne_zero.1 hne', ?_⟩
      have hu : P.x (.inr i) (𝓑.t - algebraMap F K c) ∈ Ξ i := by
        simp only [h_step_53136, Finset.mem_union]; exact Or.inr (Finset.mem_image.2 ⟨_, h_step_51829, rfl⟩)
      have hb := h_step_52590 i _ hu
      have hD1 : 𝓑.D (𝓑.t - algebraMap F K c) = 1 := by
        rw [map_sub, 𝓑.fld_969, Derivation.map_algebraMap, sub_zero]
      rw [eq_of_number_field_lem_70 hz i hmem (hstab i _ hmem) aux_sym_8036, h_step_28402, hD1, aux_sym_3753, one_div] at hb
      exact hb
    have h_step_18425 : ∀ b, aux_sym_42 (q b) 𝓑.t ∈ cs := fun b =>
      Finset.mem_union_left _ (Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩)
    have h_step_52778 : ∀ e ≤ Fintype.card 𝓑.AuxNs73, ((e : ℕ) : F) ∈ cs := fun e he =>
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, Finset.mem_range.2 (Nat.lt_succ_of_le he), rfl⟩)
    have h_step_43613 : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
        (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
        (∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) →
        ∀ i (c : F), (∃ l ≠ i, c = aux_sym_42 (x l) 𝓑.t) ∨ (∃ j, c = aux_sym_42 (q j) 𝓑.t) ∨
          (∃ e ≤ Fintype.card 𝓑.AuxNs73, c = (e : ℕ)) → aux_sym_42 (x i) 𝓑.t ≠ c ∧ w (aux_sym_42 (x i) 𝓑.t - c)⁻¹ ≤ μ i := by
      intro w μ h_step_52590 hd i c hc
      rcases hc with ⟨l, hl, rfl⟩ | ⟨b, rfl⟩ | ⟨e, he, rfl⟩
      · have hti : 𝓑.t ∈ (x i).1 := ((hx i).2.1.2.2 𝓑.t (Or.inl rfl)).1
        have aux_sym_3877 : 𝓑.t ∈ (x l).1 := ((hx l).2.1.2.2 𝓑.t (Or.inl rfl)).1
        have h1 := hz.mem (.inr i) _ hti
        have h2 := hz.mem (.inr l) _ aux_sym_3877
        simp only [Sum.elim_inr] at h1 h2
        have hsub : z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) = aux_sym_42 (x i) 𝓑.t - aux_sym_42 (x l) 𝓑.t := by
          rw [aux_lem_432 z h1.1 h2.1, h1.2, h2.2]
        have h_step_832 : P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ 𝒰 := by
          have aux_sym_7472 : (i, l) ∈ (Finset.univ : Finset (M × M)).filter fun aux_sym_3428 => aux_sym_3428.1 ≠ aux_sym_3428.2 :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hl h.symm⟩
          simp only [h𝒰, Finset.mem_union]
          exact Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨_, aux_sym_7472, rfl⟩)))
        have aux_sym_8036 := hU _ h_step_832
        rw [hsub] at aux_sym_8036
        refine ⟨sub_ne_zero.1 aux_sym_8036, ?_⟩
        have := hd i l hl
        rwa [hsub] at this
      · exact hTs w μ h_step_52590 i _ (h_step_18425 b)
      · exact hTs w μ h_step_52590 i _ (h_step_52778 e he)
    obtain ⟨c, m, e, h_step_6859, hb⟩ := card_coeff_ne_zero_of_number_field_lem hPG h_step_10607 h_step_51813 aux_sym_5794 hPow h_step_39906 aux_sym_1388 h_step_43054 h_step_13557 G h_step_48755.1 h_step_36959 𝓑 y H
      q aux_sym_4373 aux_sym_5690 Γ g k k' D₀ D₁ g'' aux_sym_9989 h_step_45766 le_rfl h_step_55163 h_step_36978 h_step_21670 hg1 hg2 le_rfl M P j hM hMg x z
      (fun i => (hx i).2.1) hz hsx aux_sym_6395
    have h_step_35841 : 1 ≤ aux_sym_9989 := Nat.one_le_iff_ne_zero.2 (by have := hlt g''; omega)
    have h_step_48183 : L.factorial ∣ N := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
    refine ⟨c, m, e, h_step_6859, fun w μ hw hμ => ⟨fun ν hν _ hΛ h_step_52590 => ⟨fun i => ?_, fun hd a i => ?_⟩,
      fun hna hS1 hN1 aux_sym_7047 => ⟨fun i => ?_, ?_⟩⟩⟩
    ·
      obtain ⟨θ, h_step_37396, h_step_14488, h_step_37815, h_step_26345⟩ := h_step_10607 F w L aux_sym_9989 hw
      have h_step_14340 : Fintype.card Unit ≤ g := by
        have := Fintype.card_pos (α := 𝓑.AuxNs73); simp; omega
      obtain ⟨S, hS, h_step_39890⟩ := coeff_sum_iff_of_number_field_lem hPG h_step_51813 aux_sym_5794 hPow h_step_39906 aux_sym_1388 h_step_43054 G h_step_48755.1 𝓑 q aux_sym_4373 aux_sym_5690 Γ g k' D₀ D₁
        h_step_45766 le_rfl h_step_55163 Unit (fun _ => x i) h_step_14340 (fun _ => hstab i) w (fun _ => μ i) ν θ
        (fun _ => hμ i) hν h_step_37396 h_step_14488 h_step_37815 (fun _ => h_step_13255 w μ ν hΛ h_step_52590 hμ i) (by
          intro u c hc
          rcases hc with ⟨l, hl, -⟩ | ⟨b, rfl⟩ | ⟨e', aux_sym_7719, rfl⟩
          · exact absurd (Subsingleton.elim l u) hl
          · exact hTs w μ h_step_52590 i _ (h_step_18425 b)
          · exact hTs w μ h_step_52590 i _ (h_step_52778 e' aux_sym_7719))
      have h_step_44250 := mvpoly_aeval_le_of_coeff_lem w S (μ i) ν θ (fun α ρ l a => hS α ρ l a) h_step_40869
        (fun a => aux_sym_42 (x i) (𝓑.s a)) (h_step_39890 _ h_step_53879)
      have h_step_51869 : ∀ a, z.val (aux_sym_317 P (.inr i) a) = aux_sym_42 (x i) (𝓑.s a) := fun a => by
        have h := hz.mem (.inr i) _ (hsx i a)
        simp only [Sum.elim_inr] at h
        exact h.2
      have aux_sym_1515 : z.val (hh i) = MvPolynomial.aeval (fun a => aux_sym_42 (x i) (𝓑.s a)) aux_sym_9083 ^ p := by
        simp only [h_step_28323]
        rw [mvpoly_aeval_of_number_field_lem aux_sym_5794 hz i (hsx i) aux_sym_9083 p]
        simp_rw [h_step_51869]
      rw [aux_sym_1515, map_pow]
      rw [map_pow, h_step_5827] at h_step_44250
      have h_step_32036 : θ ^ (D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)) ≤ θ ^ aux_sym_9989 :=
        pow_le_pow_right₀ h_step_37396 (hg2.trans (hlt g'').le)
      have hρ : ((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1) ≤ ((D₁.factorial ^ 2 : ℕ) : ℝ) / (k + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.succ_le_succ hkk')
      have hν' : ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1)) ≤ ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hν hρ
      have h_step_33373 : 0 ≤ μ i ^ (D₁.factorial ^ 2) := pow_nonneg (hμ i).le _
      have h_step_3017 : 0 ≤ ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1)) := Real.rpow_nonneg (by linarith) _
      calc _ ≤ θ ^ (D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)) * μ i ^ (D₁.factorial ^ 2) *
              ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1)) := h_step_44250
        _ ≤ (max 1 (w (N : F)) * max 1 (w (N : F)⁻¹)) * μ i ^ (D₁.factorial ^ 2) *
              ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k + 1)) := by
            gcongr
            · exact h_step_32036.trans (by simpa [hN] using h_step_26345)
    · exact (hb w μ hw hμ).1 ν hν (h_step_13255 w μ ν hΛ h_step_52590 hμ) (h_step_43613 w μ h_step_52590 hd) a i
    ·
      have aux_sym_9303 : w (L.factorial : F) = 1 := aux_eq_lem_13462 w hna h_step_48183 hN1
      have hc1 : ∀ β, w (aux_sym_9083.coeff β) ≤ 1 := fun β =>
        h_step_420 w L hna hS1 aux_sym_9303 e₀ he₀ D β (by rw [hL]; omega)
      have := mvpoly_aeval_le_of_number_field_lem aux_sym_5794 hz i (hsx i) w hna h_step_40869 hc1 (hμ i).le (aux_sym_7047 i) p
      rwa [h_step_5827] at this
    · have aux_sym_9303 : w (L.factorial : F) = 1 := aux_eq_lem_13462 w hna h_step_48183 hN1
      exact (hb w μ hw hμ).2 hna (fun e' aux_sym_7719 D' β hD' => h_step_420 w L hna hS1 aux_sym_9303 e' aux_sym_7719 D' β (by rw [hL]; omega))
        aux_sym_7047

end AuxNs3019.AuxNs6255
