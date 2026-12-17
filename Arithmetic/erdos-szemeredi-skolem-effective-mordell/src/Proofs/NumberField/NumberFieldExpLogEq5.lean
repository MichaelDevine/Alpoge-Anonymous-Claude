module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace88

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261
open Finset Real NumberField IsDedekindDomain
open scoped Pointwise Classical

private lemma log_sum_eq_of_finset_lem_3 {Ω α : Type} (s : Finset Ω) (V : Ω → α) :
    (aux_sym_4778.aux_sym_250 s).aux_sym_6188 V = ∑ ω ∈ s, (Real.log #s - Real.log #{ω' ∈ s | V ω' = V ω}) / #s := by
  unfold aux_sym_4778.aux_sym_6188
  rw [Finset.sum_comp (fun x => (Real.log #s - Real.log #{ω' ∈ s | V ω' = x}) / #s) V]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
  have hpos : 0 < #{ω' ∈ s | V ω' = V ω} := Finset.card_pos.mpr ⟨ω, by simp [hω]⟩
  have hs : 0 < #s := Finset.card_pos.mpr ⟨ω, hω⟩
  have h_step_16837 : (aux_sym_4778.aux_sym_250 s).aux_sym_10912 (fun ω' => V ω' = V ω) = #{ω' ∈ s | V ω' = V ω} / #s := by
    simp [aux_sym_4778.aux_sym_10912, aux_sym_4778.aux_sym_250, div_eq_mul_inv]
  rw [h_step_16837, nsmul_eq_mul, Real.negMulLog, Real.log_div (by positivity) (by positivity)]
  field_simp
  ring

private def finsetDef_303 {Ω β : Type} (s : Finset Ω) (Y : Ω → β) (ω : Ω) : ℕ := #{ω' ∈ s | Y ω' = Y ω}

private lemma log_sum_eq_of_finset_lem_4 {Ω α β : Type} (s : Finset Ω) (X : Ω → α) (Y : Ω → β) :
    (aux_sym_4778.aux_sym_250 s).auxDef_13926 X Y = (∑ ω ∈ s, (Real.log (finsetDef_303 s Y ω) -
      Real.log (finsetDef_303 s (fun ω => (X ω, Y ω)) ω))) / #s := by
  rw [aux_sym_4778.auxDef_13926, log_sum_eq_of_finset_lem_3, log_sum_eq_of_finset_lem_3, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [finsetDef_303]
  rw [div_sub_div_same, sub_sub_sub_cancel_left]
  convert rfl using 4
  congr 2
  ext
  simp only [Finset.mem_filter]

private lemma of_finset_lem_257 {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) : (aux_sym_4778.aux_sym_250 s).sumDef_69 := by
  have h : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  refine ⟨fun _ => by simp only [aux_sym_4778.aux_sym_250]; positivity, ?_⟩
  simp only [aux_sym_4778.aux_sym_250, Finset.sum_const, nsmul_eq_mul]
  field_simp

private lemma le_of_finset_lem_54 {Ω β : Type} (s : Finset Ω) (t : Finset β) (f : Ω → β)
    (hf : ∀ ω ∈ s, f ω ∈ t) {M : ℝ} (hM : 0 ≤ M) :
    (#{ω ∈ s | (finsetDef_303 s f ω : ℝ) ≤ M} : ℝ) ≤ #t * M := by
  set S := {ω ∈ s | (finsetDef_303 s f ω : ℝ) ≤ M} with h_step_38171
  have hS : ∀ ω ∈ S, f ω ∈ t := fun ω hω => hf ω (Finset.mem_filter.mp hω).1
  rw [Finset.card_eq_sum_card_fiberwise hS, show (#t : ℝ) * M = ∑ _y ∈ t, M by simp]
  push_cast
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : ∃ ω ∈ S, f ω = y
  · obtain ⟨ω, hω, rfl⟩ := h
    have hsub : {ω' ∈ S | f ω' = f ω} ⊆ {ω' ∈ s | f ω' = f ω} :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (Finset.mem_filter.mp hω).2
  · push Not at h
    rw [Finset.filter_false_of_mem h]
    simpa using hM

private lemma aux_eq_lem_13891 {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K)))
    (B C : Finset K) (σ : AuxNs343 K) (hC : (0 : K) ∉ C) :
    σ.aux_sym_7170 P B C = (∑ ω ∈ σ.A' ×ˢ B ×ˢ C,
      (Real.log (finsetDef_303 (σ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)) ω) +
        Real.log (finsetDef_303 (σ.A' ×ˢ B ×ˢ C)
          (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) ω) -
        Real.log #C - Real.log #B)) / #(σ.A' ×ˢ B ×ˢ C) := by
  rw [AuxNs343.aux_sym_7170, AuxNs343.aux_decl_3, log_sum_eq_of_finset_lem_4, log_sum_eq_of_finset_lem_4, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω hω => ?_
  obtain ⟨a₀, b₀, c₀⟩ := ω
  obtain ⟨ha, hb, hc⟩ : a₀ ∈ σ.A' ∧ b₀ ∈ B ∧ c₀ ∈ C := by simpa using hω
  have hc₀ : c₀ ≠ 0 := fun h => hC (h ▸ hc)
  have h1 : finsetDef_303 (σ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1, ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)) (a₀, b₀, c₀) = #C := by
    unfold finsetDef_303
    refine (congrArg Finset.card (?_ : _ = {a₀} ×ˢ {b₀} ×ˢ C)).trans (by simp)
    ext ⟨a, b, c⟩
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, -, hc'⟩, h₁, h₂, -⟩
      subst h₁
      exact ⟨rfl, add_left_cancel h₂, hc'⟩
    · rintro ⟨rfl, rfl, hc'⟩
      exact ⟨⟨ha, hb, hc'⟩, rfl, rfl, rfl⟩
  have h2 : finsetDef_303 (σ.A' ×ˢ B ×ˢ C)
      (fun ω => (ω.2.2, ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) (a₀, b₀, c₀) = #B := by
    unfold finsetDef_303
    refine (congrArg Finset.card (?_ : _ = {a₀} ×ˢ B ×ˢ {c₀})).trans (by simp)
    ext ⟨a, b, c⟩
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, hb', -⟩, h₁, h₂, -, -⟩
      subst h₁
      exact ⟨mul_right_cancel₀ hc₀ h₂, hb', rfl⟩
    · rintro ⟨rfl, hb', rfl⟩
      exact ⟨⟨ha, hb', hc⟩, rfl, rfl, rfl, rfl⟩
  rw [h1, h2]
  ring

private lemma of_number_field_finset_lem_8 {K : Type} [Field K] [NumberField K] (B C : Finset K) (σ : AuxNs343 K)
    (ω : K × K × K) :
    finsetDef_303 (σ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) ω =
      #B * σ.aux_sym_10513 C ω.1 ω.2.2 := by
  have hq : ∀ (s : Setoid K) (x y : K), Quotient.mk s x = Quotient.mk s y ↔ s.r y x :=
    fun s x y => ⟨fun h => Setoid.symm (Quotient.exact h), fun h => Quotient.sound (Setoid.symm h)⟩
  unfold finsetDef_303 AuxNs343.aux_sym_10513
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun p => (p.2.1, p.1, p.2.2)) (fun p => (p.2.1, p.1, p.2.2)) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨a, b, c⟩ h
    simp only [mem_coe, mem_filter, mem_product, Prod.mk.injEq, hq] at h ⊢
    exact ⟨h.1.2.1, ⟨⟨h.1.1, h.1.2.2⟩, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  · rintro ⟨b, a, c⟩ h
    simp only [mem_coe, mem_filter, mem_product, Prod.mk.injEq, hq] at h ⊢
    exact ⟨⟨h.2.1.1, h.1, h.2.1.2⟩, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private lemma le_of_finset_lem_28 {Ω β : Type} {s : Finset Ω} (Y : Ω → β) {ω : Ω} (h : ω ∈ s) :
    1 ≤ finsetDef_303 s Y ω :=
  Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨h, rfl⟩⟩

private lemma le_of_finset_lem_63 {Ω β γ : Type} {s t : Finset Ω} (hst : s ⊆ t) (Y : Ω → β) (Z : Ω → γ) (ω : Ω)
    (h : ∀ ω' ∈ s, Y ω' = Y ω → Z ω' = Z ω) : finsetDef_303 s Y ω ≤ finsetDef_303 t Z ω :=
  Finset.card_le_card fun ω' h_step_22505 => by
    rw [Finset.mem_filter] at h_step_22505 ⊢
    exact ⟨hst h_step_22505.1, h ω' h_step_22505.1 h_step_22505.2⟩

private lemma eq_of_finset_lem_361 {Ω β γ : Type} {s : Finset Ω} (Y : Ω → β) (Z : Ω → γ) (ω : Ω)
    (h : ∀ ω' ∈ s, Y ω' = Y ω ↔ Z ω' = Z ω) : finsetDef_303 s Y ω = finsetDef_303 s Z ω :=
  congrArg Finset.card (Finset.filter_congr h)

theorem aux_decl_297 : AuxNs20 := by
  unfold AuxNs20
  intro hE η κ R₀ K _ _ P A B C N n₀ h_step_48375 L hη h_step_21851 hκ h_step_38926 hR₀ hA hB hC h_step_37854 aux_sym_9176 hAN hBN h_step_12645 hR hm h_step_53620 hsum aux_sym_8200
    hres hL hdisj hcover h_step_19785
  have h_step_44391 : (A ×ˢ B ×ˢ C).Nonempty := hA.product (hB.product hC)
  have h_step_26016 : (0 : ℝ) < #(A ×ˢ B ×ˢ C) := by exact_mod_cast h_step_44391.card_pos
  have h_step_20058 : (#(A ×ˢ B ×ˢ C) : ℝ) = #A * #B * #C := by simp [mul_assoc]
  have h_step_51935 : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have h_step_35682 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have h_step_9145 : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hA.card_pos.trans_le hAN
  have h_step_7190 : (0 : ℝ) < N := by linarith
  set m := Real.log N with h_step_20199
  have hκη : 0 < κ * η := mul_pos hκ hη
  have h_step_8623 : 60 ≤ κ * η * m := by rw [div_le_iff₀ hκη] at hm; linarith
  have hm0 : 0 < m := by have := div_pos (by norm_num : (0 : ℝ) < 60) hκη; linarith
  have h_step_29504 : 0 < η * m := mul_pos hη hm0
  set T := Real.exp (η * m) / 10 with h_step_53689
  have hT : 0 < T := by positivity
  have h_step_8625 : Real.log T = η * m - Real.log 10 := by
    rw [h_step_53689, Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
  have h_step_13972 : (0 : ℝ) < R₀ := by exact_mod_cast hR₀
  have h_step_42703 : Real.log (10 * R₀) = Real.log 10 + Real.log R₀ := Real.log_mul (by norm_num) h_step_13972.ne'
  have h_step_33487 : 0 ≤ Real.log R₀ := Real.log_nonneg (by exact_mod_cast hR₀)
  set δ := η * m - Real.log (10 * R₀) with h_step_52427
  have hδ : 9 / 10 * (η * m) ≤ δ := by rw [h_step_52427]; linarith
  have aux_sym_6035 : 0 < δ := by linarith
  have h_step_50908 : δ ≤ Real.log T := by rw [h_step_8625, h_step_52427, h_step_42703]; linarith
  have h_step_22520 : (N : ℝ) ^ (-η) = Real.exp (-(η * m)) := by
    rw [Real.rpow_def_of_pos h_step_7190]; congr 1; ring
  have hmem : ∀ ω ∈ A ×ˢ B ×ˢ C, ω.1 ∈ A ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω h => by simpa using h
  have htop : ∀ x y : K, Quotient.mk (⊤ : Setoid K) x = Quotient.mk ⊤ y := fun _ _ => Quotient.sound trivial
  obtain ⟨h_step_36325, h_step_38421⟩ : ∃ f : K × K × K → ℕ,
      ∀ ω, f ω = finsetDef_303 (A ×ˢ B ×ˢ C) (fun ω => ω.1 + ω.2.1) ω := ⟨_, fun _ => rfl⟩
  obtain ⟨h_step_40903, h_step_35124⟩ : ∃ f : K × K × K → ℕ,
      ∀ ω, f ω = finsetDef_303 (A ×ˢ B ×ˢ C) (fun ω => ω.1 * ω.2.2) ω := ⟨_, fun _ => rfl⟩
  obtain ⟨h_step_50554, h_step_33226⟩ : ∃ f : K × K × K → ℕ,
      ∀ ω, f ω = finsetDef_303 (A ×ˢ B ×ˢ C) (fun ω => (Quotient.mk h_step_48375 ω.2.2, ω.1 * ω.2.2)) ω := ⟨_, fun _ => rfl⟩
  obtain ⟨h_step_11442, h_step_19786⟩ : ∃ f : AuxNs343 K → K × K × K → ℕ, ∀ τ ω,
      f τ ω = finsetDef_303 (τ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1 + ω.2.1, aux_sym_269 P τ.n ω.1)) ω := ⟨_, fun _ _ => rfl⟩
  obtain ⟨h_step_8775, h_step_12503⟩ : ∃ f : AuxNs343 K → K × K × K → ℕ, ∀ τ ω,
      f τ ω = finsetDef_303 (τ.A' ×ˢ B ×ˢ C)
        (fun ω => (ω.1 * ω.2.2, Quotient.mk τ.lam ω.1, Quotient.mk τ.mu ω.2.2)) ω := ⟨_, fun _ _ => rfl⟩
  have aux_sym_11019 : ∀ g : K × K × K → ℝ, ∑ ω ∈ A ×ˢ B ×ˢ C, g ω = ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, g ω := by
    intro g
    have hU : A ×ˢ B ×ˢ C = L.biUnion fun τ => τ.A' ×ˢ B ×ˢ C := by
      ext ⟨a, b, c⟩
      simp only [mem_product, mem_biUnion]
      rw [← hcover, mem_biUnion]
      constructor
      · rintro ⟨⟨τ, hτ, ha⟩, hb, hc⟩
        exact ⟨τ, hτ, ha, hb, hc⟩
      · rintro ⟨τ, hτ, ha, hb, hc⟩
        exact ⟨⟨τ, hτ, ha⟩, hb, hc⟩
    rw [hU, Finset.sum_biUnion]
    intro τ hτ τ' hτ' aux_sym_8036
    exact Finset.disjoint_product.mpr (Or.inl (hdisj hτ hτ' aux_sym_8036))
  have hsub : ∀ τ ∈ L, τ.A' ×ˢ B ×ˢ C ⊆ A ×ˢ B ×ˢ C :=
    fun τ hτ => Finset.product_subset_product_left (hL τ hτ).1.1
  have h_step_13645 : ∀ τ ∈ L, ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 1 ≤ h_step_11442 τ ω ∧ h_step_11442 τ ω ≤ h_step_36325 ω := by
    intro τ hτ ω hω
    rw [h_step_19786, h_step_38421]
    exact ⟨le_of_finset_lem_28 _ hω, le_of_finset_lem_63 (hsub τ hτ) _ _ ω fun ω' _ h => congrArg Prod.fst h⟩
  have h_step_24224 : ∀ τ ∈ L, ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 1 ≤ h_step_8775 τ ω ∧ h_step_8775 τ ω ≤ h_step_40903 ω := by
    intro τ hτ ω hω
    rw [h_step_12503, h_step_35124]
    exact ⟨le_of_finset_lem_28 _ hω, le_of_finset_lem_63 (hsub τ hτ) _ _ ω fun ω' _ h => congrArg Prod.fst h⟩
  have h_step_55447 : ∀ τ ∈ L, τ.auxDef_14190 P → ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, h_step_11442 τ ω ≤ #C := by
    intro τ hτ hd ω hω
    obtain ⟨a₀, b₀, c₀⟩ := ω
    obtain ⟨ha, hb, hc⟩ : a₀ ∈ τ.A' ∧ b₀ ∈ B ∧ c₀ ∈ C := by simpa using hω
    rw [h_step_19786]
    unfold finsetDef_303
    refine (Finset.card_le_card (?_ : _ ⊆ {a₀} ×ˢ {b₀} ×ˢ C)).trans (by simp)
    rintro ⟨a, b, c⟩ h
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq] at h ⊢
    have aux_sym_9233 : a = a₀ := hd a h.1.1 a₀ ha h.2.2
    subst aux_sym_9233
    exact ⟨rfl, add_left_cancel h.2.1, h.1.2.2⟩
  have hrx : ∀ τ ∈ L, ∀ ω, h_step_8775 τ ω = #B * τ.aux_sym_10513 C ω.1 ω.2.2 := fun τ _ ω => by
    rw [h_step_12503, of_number_field_finset_lem_8]
  have hstart : (AuxNs343.aux_decl_134 A n₀ h_step_48375).aux_sym_7170 P B C = (∑ ω ∈ A ×ˢ B ×ˢ C, (Real.log (h_step_36325 ω) +
      Real.log (h_step_50554 ω) - Real.log #C - Real.log #B)) / #(A ×ˢ B ×ˢ C) := by
    rw [aux_eq_lem_13891 P B C _ aux_sym_9176]
    simp only [AuxNs343.aux_decl_134]
    congr 1
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [h_step_38421, h_step_33226, eq_of_finset_lem_361 (fun ω => (ω.1 + ω.2.1, aux_sym_269 P n₀ ω.1)) (fun ω => ω.1 + ω.2.1) ω,
      eq_of_finset_lem_361 (fun ω => (ω.1 * ω.2.2, Quotient.mk (⊤ : Setoid K) ω.1, Quotient.mk h_step_48375 ω.2.2))
        (fun ω => (Quotient.mk h_step_48375 ω.2.2, ω.1 * ω.2.2)) ω]
    · intro ω' _
      simp only [Prod.mk.injEq, htop ω'.1 ω.1, true_and]
      exact and_comm
    · intro ω' h_step_22505
      simp only [Prod.mk.injEq, hres ω'.1 (hmem ω' h_step_22505).1 ω.1 (hmem ω hω).1, and_true]
  have h_step_8849 : ∑ τ ∈ L, (#τ.A' / #A : ℝ) * τ.aux_sym_7170 P B C = (∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C,
      (Real.log (h_step_11442 τ ω) + Real.log (h_step_8775 τ ω) - Real.log #C - Real.log #B)) / #(A ×ˢ B ×ˢ C) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [aux_eq_lem_13891 P B C τ aux_sym_9176]
    simp only [← h_step_19786, ← h_step_12503]
    have hA' : (0 : ℝ) < #τ.A' := by exact_mod_cast (hL τ hτ).1.2.1.card_pos
    simp only [card_product, Nat.cast_mul]
    field_simp
  rw [log_sum_eq_of_finset_lem_4] at h_step_53620
  simp only [← h_step_35124, ← h_step_33226] at h_step_53620
  have h_step_47910 : (AuxNs343.aux_decl_134 A n₀ h_step_48375).aux_sym_3103 P B C ≤ 6 * m := by
    have hP := of_finset_lem_257 h_step_44391
    have hb : ∀ {α β : Type} (X : K × K × K → α) (Y : K × K × K → β) (t : Finset α) (M : ℝ),
        (∀ ω ∈ A ×ˢ B ×ˢ C, X ω ∈ t) → (#t : ℝ) ≤ M →
        (aux_sym_4778.aux_sym_250 (A ×ˢ B ×ˢ C)).auxDef_13926 X Y ≤ Real.log M := by
      intro α β X Y t M hX hM
      obtain ⟨-, h1, h2, -⟩ := hE (aux_sym_4778.aux_sym_250 (A ×ˢ B ×ˢ C)) X Y Y hP
      have hsub : (A ×ˢ B ×ˢ C).image X ⊆ t := by
        intro x hx
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
        exact hX ω hω
      have hpos : (0 : ℝ) < #((A ×ˢ B ×ˢ C).image X) := by exact_mod_cast (h_step_44391.image X).card_pos
      refine h1.trans (h2.trans (Real.log_le_log hpos ?_))
      exact (by exact_mod_cast Finset.card_le_card hsub : (#((A ×ˢ B ×ˢ C).image X) : ℝ) ≤ #t).trans hM
    have h_step_18140 : (#A : ℝ) ≤ N := by exact_mod_cast hAN
    have h_step_20157 : (#B : ℝ) ≤ N := by exact_mod_cast hBN
    have h_step_28773 : (#C : ℝ) ≤ N := by exact_mod_cast h_step_12645
    have hAC : (#(A * C) : ℝ) ≤ N * N := by
      calc (#(A * C) : ℝ) ≤ #A * #C := by exact_mod_cast Finset.card_mul_le
        _ ≤ N * N := by gcongr
    have h_step_22627 : Real.log (N * N) = 2 * m := by rw [Real.log_mul h_step_7190.ne' h_step_7190.ne']; ring
    unfold AuxNs343.aux_sym_3103 AuxNs343.aux_decl_3
    simp only [AuxNs343.aux_decl_134]
    have t1 := hb (fun ω => ω.1) (fun ω => aux_sym_269 P n₀ ω.1) A N (fun ω h => (hmem ω h).1) h_step_18140
    have t2 := hb (fun ω => ω.2.1) (fun ω => aux_sym_269 P n₀ ω.2.1) B N (fun ω h => (hmem ω h).2.1) h_step_20157
    have aux_sym_9222 := hb (fun ω => ω.1) (fun ω => Quotient.mk (⊤ : Setoid K) ω.1) A N (fun ω h => (hmem ω h).1) h_step_18140
    have aux_sym_8421 := hb (fun ω => ω.2.2) (fun ω => Quotient.mk h_step_48375 ω.2.2) C N (fun ω h => (hmem ω h).2.2) h_step_28773
    have aux_sym_9739 := hb (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk (Setoid.comap Prod.snd h_step_48375) (ω.1, ω.2.2)) (A * C)
      (N * N) (fun ω h => Finset.mul_mem_mul (hmem ω h).1 (hmem ω h).2.2) hAC
    rw [h_step_22627] at aux_sym_9739
    linarith
  have h_step_50452 : (#{ω ∈ A ×ˢ B ×ˢ C | (h_step_36325 ω : ℝ) ≤ #C * T} : ℝ) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
    simp only [h_step_38421]
    refine (le_of_finset_lem_54 _ (A + B) _
      (fun ω hω => Finset.add_mem_add (hmem ω hω).1 (hmem ω hω).2.1) (by positivity)).trans ?_
    rw [h_step_20058]
    calc (#(A + B) : ℝ) * (#C * T) ≤ (#A * #B * (N : ℝ) ^ (-η)) * (#C * T) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = #A * #B * #C * (Real.exp (-(η * m)) * Real.exp (η * m)) / 10 := by rw [h_step_22520, h_step_53689]; ring
      _ = #A * #B * #C / 10 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h_step_974 : (#{ω ∈ A ×ˢ B ×ˢ C | (h_step_40903 ω : ℝ) ≤ #B * T} : ℝ) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
    simp only [h_step_35124]
    refine (le_of_finset_lem_54 _ (A * C) _
      (fun ω hω => Finset.mul_mem_mul (hmem ω hω).1 (hmem ω hω).2.2) (by positivity)).trans ?_
    rw [h_step_20058]
    calc (#(A * C) : ℝ) * (#B * T) ≤ (#A * #C * (N : ℝ) ^ (-η)) * (#B * T) :=
          mul_le_mul_of_nonneg_right aux_sym_8200 (by positivity)
      _ = #A * #B * #C * (Real.exp (-(η * m)) * Real.exp (η * m)) / 10 := by rw [h_step_22520, h_step_53689]; ring
      _ = #A * #B * #C / 10 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h_step_12790 : ∀ {x y : ℕ}, 1 ≤ x → x ≤ y → Real.log x ≤ Real.log y := fun hx hxy =>
    Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hxy)
  have he : ∀ τ ∈ L, ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 0 ≤ Real.log (h_step_36325 ω) - Real.log (h_step_11442 τ ω) ∧
      0 ≤ Real.log (h_step_40903 ω) - Real.log (h_step_8775 τ ω) := fun τ hτ ω hω =>
    ⟨sub_nonneg.mpr (h_step_12790 (h_step_13645 τ hτ ω hω).1 (h_step_13645 τ hτ ω hω).2),
      sub_nonneg.mpr (h_step_12790 (h_step_24224 τ hτ ω hω).1 (h_step_24224 τ hτ ω hω).2)⟩
  have h_step_38439 : ∀ τ ∈ L, (#(τ.A' ×ˢ B ×ˢ C) : ℝ) ≤ ∑ ω ∈ τ.A' ×ˢ B ×ˢ C,
      ((if (h_step_36325 ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) + 2 * (if (h_step_40903 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
        2 / δ * ((Real.log (h_step_36325 ω) - Real.log (h_step_11442 τ ω)) +
          (Real.log (h_step_40903 ω) - Real.log (h_step_8775 τ ω)))) := by
    intro τ hτ
    have hg1 : ∀ ω, 0 ≤ (if (h_step_36325 ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) := fun ω => by split_ifs <;> norm_num
    have hg2 : ∀ ω, 0 ≤ (if (h_step_40903 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) := fun ω => by split_ifs <;> norm_num
    rcases (hL τ hτ).2.2 with hd | hx
    · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum fun ω hω => ?_
      obtain ⟨he1, aux_sym_5187⟩ := he τ hτ ω hω
      have hpos : 0 ≤ 2 / δ * ((Real.log (h_step_36325 ω) - Real.log (h_step_11442 τ ω)) +
          (Real.log (h_step_40903 ω) - Real.log (h_step_8775 τ ω))) := by positivity
      by_cases h1 : (h_step_36325 ω : ℝ) ≤ #C * T
      · simp only [h1, ↓reduceIte]
        linarith [hg2 ω]
      · push Not at h1
        have aux_sym_2961 : Real.log (#C * T) < Real.log (h_step_36325 ω) := Real.log_lt_log (by positivity) h1
        rw [Real.log_mul h_step_9145.ne' hT.ne'] at aux_sym_2961
        have aux_sym_7560 : Real.log (h_step_11442 τ ω) ≤ Real.log #C := h_step_12790 (h_step_13645 τ hτ ω hω).1 (h_step_55447 τ hτ hd ω hω)
        have h_step_47924 : δ ≤ (Real.log (h_step_36325 ω) - Real.log (h_step_11442 τ ω)) +
            (Real.log (h_step_40903 ω) - Real.log (h_step_8775 τ ω)) := by linarith
        have h2 : 2 ≤ 2 / δ * ((Real.log (h_step_36325 ω) - Real.log (h_step_11442 τ ω)) +
            (Real.log (h_step_40903 ω) - Real.log (h_step_8775 τ ω))) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ aux_sym_6035]
          linarith
        linarith [hg1 ω, hg2 ω]
    · have hx' : (#(τ.A' ×ˢ B ×ˢ C) : ℝ) ≤
          2 * #{ω ∈ τ.A' ×ˢ B ×ˢ C | τ.aux_sym_10513 C ω.1 ω.2.2 < R₀} := by
        rw [card_product, card_product, ← mul_assoc]
        exact_mod_cast hx
      refine hx'.trans ?_
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
      have hnn : ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 0 ≤ 2 * ((if (h_step_40903 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
          1 / δ * ((Real.log (h_step_36325 ω) - Real.log (h_step_11442 τ ω)) +
            (Real.log (h_step_40903 ω) - Real.log (h_step_8775 τ ω)))) := fun ω hω => by
        obtain ⟨he1, aux_sym_5187⟩ := he τ hτ ω hω
        have := hg2 ω
        positivity
      calc ∑ ω ∈ τ.A' ×ˢ B ×ˢ C with τ.aux_sym_10513 C ω.1 ω.2.2 < R₀, 2 * ((1 : ℕ) : ℝ)
          ≤ ∑ ω ∈ τ.A' ×ˢ B ×ˢ C with τ.aux_sym_10513 C ω.1 ω.2.2 < R₀,
              2 * ((if (h_step_40903 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
                1 / δ * ((Real.log (h_step_36325 ω) - Real.log (h_step_11442 τ ω)) +
                  (Real.log (h_step_40903 ω) - Real.log (h_step_8775 τ ω)))) := by
            refine Finset.sum_le_sum fun ω h_step_22505 => ?_
            obtain ⟨hω, hlt⟩ := Finset.mem_filter.mp h_step_22505
            obtain ⟨he1, aux_sym_5187⟩ := he τ hτ ω hω
            have hpos : 0 ≤ 1 / δ * ((Real.log (h_step_36325 ω) - Real.log (h_step_11442 τ ω)) +
                (Real.log (h_step_40903 ω) - Real.log (h_step_8775 τ ω))) := by positivity
            by_cases h2 : (h_step_40903 ω : ℝ) ≤ #B * T
            · simp only [h2, ↓reduceIte]
              push_cast
              linarith
            · push Not at h2
              have aux_sym_2961 : Real.log (#B * T) < Real.log (h_step_40903 ω) := Real.log_lt_log (by positivity) h2
              rw [Real.log_mul h_step_35682.ne' hT.ne'] at aux_sym_2961
              have hlt' : (h_step_8775 τ ω : ℝ) < #B * R₀ := by
                rw [hrx τ hτ ω]
                push_cast
                exact mul_lt_mul_of_pos_left (by exact_mod_cast hlt) h_step_35682
              have aux_sym_7560 : Real.log (h_step_8775 τ ω) < Real.log (#B * R₀) :=
                Real.log_lt_log (by exact_mod_cast (h_step_24224 τ hτ ω hω).1) hlt'
              rw [Real.log_mul h_step_35682.ne' h_step_13972.ne'] at aux_sym_7560
              have h_step_47924 : δ ≤ (Real.log (h_step_36325 ω) - Real.log (h_step_11442 τ ω)) +
                  (Real.log (h_step_40903 ω) - Real.log (h_step_8775 τ ω)) := by
                rw [h_step_52427, h_step_42703]
                linarith
              have h3 : 1 ≤ 1 / δ * ((Real.log (h_step_36325 ω) - Real.log (h_step_11442 τ ω)) +
                  (Real.log (h_step_40903 ω) - Real.log (h_step_8775 τ ω))) := by
                rw [div_mul_eq_mul_div, le_div_iff₀ aux_sym_6035]
                linarith
              push_cast
              linarith [hg2 ω]
        _ ≤ ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, 2 * ((if (h_step_40903 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
                1 / δ * ((Real.log (h_step_36325 ω) - Real.log (h_step_11442 τ ω)) +
                  (Real.log (h_step_40903 ω) - Real.log (h_step_8775 τ ω)))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω hω _ => hnn ω hω
        _ ≤ _ := by
            refine Finset.sum_le_sum fun ω _ => ?_
            rw [mul_add, ← mul_assoc, mul_one_div]
            linarith [hg1 ω]
  have h_step_44274 : (#(A ×ˢ B ×ˢ C) : ℝ) ≤ #(A ×ˢ B ×ˢ C) / 10 + 2 * (#(A ×ˢ B ×ˢ C) / 10) +
      2 / δ * ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (h_step_36325 ω) - Real.log (h_step_11442 τ ω)) +
        (Real.log (h_step_40903 ω) - Real.log (h_step_8775 τ ω))) := by
    have h1 : ∑ ω ∈ A ×ˢ B ×ˢ C, (if (h_step_36325 ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
      rw [Finset.sum_boole]
      exact h_step_50452
    have h2 : ∑ ω ∈ A ×ˢ B ×ˢ C, (if (h_step_40903 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
      rw [Finset.sum_boole]
      exact h_step_974
    rw [aux_sym_11019] at h1 h2
    calc (#(A ×ˢ B ×ˢ C) : ℝ) = ∑ τ ∈ L, (#(τ.A' ×ˢ B ×ˢ C) : ℝ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, aux_sym_11019]
          simp
      _ ≤ _ := Finset.sum_le_sum h_step_38439
      _ = ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, (if (h_step_36325 ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) +
          2 * ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, (if (h_step_40903 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
          2 / δ * ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (h_step_36325 ω) - Real.log (h_step_11442 τ ω)) +
            (Real.log (h_step_40903 ω) - Real.log (h_step_8775 τ ω))) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ _ := by gcongr
  have h_step_26927 : ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (h_step_36325 ω) - Real.log (h_step_11442 τ ω)) +
        (Real.log (h_step_40903 ω) - Real.log (h_step_8775 τ ω))) =
      ∑ ω ∈ A ×ˢ B ×ˢ C, (Real.log (h_step_36325 ω) + Real.log (h_step_50554 ω) - Real.log #C - Real.log #B) -
      ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C,
        (Real.log (h_step_11442 τ ω) + Real.log (h_step_8775 τ ω) - Real.log #C - Real.log #B) +
      ∑ ω ∈ A ×ˢ B ×ˢ C, (Real.log (h_step_40903 ω) - Real.log (h_step_50554 ω)) := by
    rw [aux_sym_11019 (fun ω => Real.log (h_step_36325 ω) + Real.log (h_step_50554 ω) - Real.log #C - Real.log #B),
      aux_sym_11019 (fun ω => Real.log (h_step_40903 ω) - Real.log (h_step_50554 ω)), ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  rw [hstart, h_step_8849] at h_step_19785
  set S := ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (h_step_36325 ω) - Real.log (h_step_11442 τ ω)) +
    (Real.log (h_step_40903 ω) - Real.log (h_step_8775 τ ω))) with h_step_38171
  have h_step_30089 : η / 70 * (AuxNs343.aux_decl_134 A n₀ h_step_48375).aux_sym_3103 P B C ≤ η / 70 * (6 * m) :=
    mul_le_mul_of_nonneg_left h_step_47910 (by positivity)
  have h_step_53616 : S / #(A ×ˢ B ×ˢ C) ≤ η * m / 10 + 4 * Real.log 2 / κ := by
    rw [h_step_26927, add_div, sub_div]
    linarith
  have hS : S ≤ #(A ×ˢ B ×ˢ C) * (η * m / 10 + 4 * Real.log 2 / κ) := by
    rw [div_le_iff₀ h_step_26016] at h_step_53616
    linarith
  have h1 : 7 / 10 * #(A ×ˢ B ×ˢ C) ≤ 2 / δ * (#(A ×ˢ B ×ˢ C) * (η * m / 10 + 4 * Real.log 2 / κ)) :=
    (by linarith : 7 / 10 * (#(A ×ˢ B ×ˢ C) : ℝ) ≤ 2 / δ * S).trans
      (mul_le_mul_of_nonneg_left hS (by positivity))
  have h3 : 7 / 10 * δ ≤ 2 * (η * m / 10 + 4 * Real.log 2 / κ) := by
    have h_step_48525 : (#(A ×ˢ B ×ˢ C) : ℝ) * (7 / 10) ≤
        #(A ×ˢ B ×ˢ C) * (2 * (η * m / 10 + 4 * Real.log 2 / κ) / δ) := by
      calc _ = 7 / 10 * (#(A ×ˢ B ×ˢ C) : ℝ) := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    have := le_of_mul_le_mul_left h_step_48525 h_step_26016
    rwa [le_div_iff₀ aux_sym_6035] at this
  have h5 := mul_le_mul_of_nonneg_right h3 hκ.le
  have aux_sym_10106 : 2 * (η * m / 10 + 4 * Real.log 2 / κ) * κ = η * m * κ / 5 + 8 * Real.log 2 := by
    field_simp
    ring
  have h7 : 9 / 10 * (η * m) * κ ≤ δ * κ := mul_le_mul_of_nonneg_right hδ hκ.le
  have h_step_21241 : κ * η * m = η * m * κ := by ring
  have h_step_11388 : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith
  linarith

end AuxNs3019.AuxNs6261
