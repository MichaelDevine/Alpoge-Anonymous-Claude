import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291

open scoped Classical
open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

omit [AuxNs699 k F] in
private theorem coeff_eq_zero_lem_48 (P : aux_sym_9762 k F) (z f : F) {i : ℤ} (hi : i < P.aux_sym_61 f) :
    (P.aux_decl_412 z f).coeff i = 0 := by
  unfold aux_sym_9762.aux_decl_412
  split_ifs with h
  · show P.aux_decl_4 z i f = 0
    unfold aux_sym_9762.aux_decl_4
    rw [ite_eq_left_iff.mpr fun h => absurd hi h]
  · simp

private theorem coeff_ne_zero_of_laurent_alg_hom_lem (hM : auxDef_6758) (P : aux_sym_9762 k F) (z : F)
    (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.aux_decl_412 z f) {u : F} (hu : u ≠ 0)
    (h0 : P.aux_sym_61 u = 0) : (φ u).coeff 0 ≠ 0 := by
  have hnn : ∀ v : F, P.aux_sym_61 v = 0 → φ v ≠ 0 → 0 ≤ (φ v).order := by
    intro v aux_sym_6589 aux_sym_8036
    by_contra hlt
    push Not at hlt
    have := (HahnSeries.coeff_order_eq_zero.not).mpr aux_sym_8036
    rw [hφ] at this hlt
    rw [coeff_eq_zero_lem_48 P z v (by rw [aux_sym_6589]; exact hlt)] at this
    exact this rfl
  have aux_sym_8200 : φ u * φ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hu, map_one]
  have hA : φ u ≠ 0 := fun h => by rw [h, zero_mul] at aux_sym_8200; exact zero_ne_one aux_sym_8200
  have hB : φ u⁻¹ ≠ 0 := fun h => by rw [h, mul_zero] at aux_sym_8200; exact zero_ne_one aux_sym_8200
  intro hc
  have h1 : (φ u).order ≠ 0 := fun h => (HahnSeries.coeff_order_eq_zero.not).mpr hA (by rw [h]; exact hc)
  have h2 := hnn u h0 hA
  have h3 := hnn u⁻¹ (by rw [P.aux_eq_lem_15486 hM hu, h0, neg_zero]) hB
  have h4 := HahnSeries.order_mul hA hB
  rw [aux_sym_8200, HahnSeries.order_one] at h4
  omega

private theorem alg_hom_exists_lem_12 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    (hH : laurentAlgHomDef_11) (hP : auxDef_7035) (P : aux_sym_9762 k F) {f : F} (hf : P.aux_decl_218 0 f) :
    ∃ c : k, P.aux_decl_218 1 (f - algebraMap k F c) := by
  obtain ⟨φ, hφ, -⟩ := hH k F P P.aux_sym_350 (P.aux_eq_lem_12895 hP)
  refine ⟨(φ f).coeff 0, ?_⟩
  by_cases hg0 : f - algebraMap k F ((φ f).coeff 0) = 0
  · exact Or.inl hg0
  have hpos : 0 ≤ P.aux_sym_61 (f - algebraMap k F ((φ f).coeff 0)) :=
    (P.aux_sym_3675 hM hA hf (P.aux_sym_1816 hC _)).resolve_left hg0
  refine Or.inr ?_
  by_contra hlt
  apply coeff_ne_zero_of_laurent_alg_hom_lem hM P P.aux_sym_350 φ hφ hg0 (by omega)
  rw [map_sub, AlgHom.commutes, HahnSeries.coeff_sub, LaurentSeries.algebraMap_apply,
    HahnSeries.C_apply]
  simp

private theorem aux_lem_8206 (aux_sym_5944 : auxDef_9554) (a : F) :
    {P : aux_sym_9762 k F | ¬ P.aux_decl_218 0 a}.Finite := by
  by_cases ha : a = 0
  · simp [aux_sym_9762.aux_decl_218, ha]
  · refine (aux_sym_5944 k F a ha).subset fun P hP => ?_
    simp only [Set.mem_ofPred_eq, aux_sym_9762.aux_decl_218, not_or, not_le] at hP ⊢
    omega

private def aux_decl_951 (hM : auxDef_6758) (P : aux_sym_9762 k F) (B : Subalgebra k F) : Subalgebra k F where
  carrier := {f | ∃ g ∈ B, ∃ h ∈ B, h ≠ 0 ∧ P.aux_sym_61 h = 0 ∧ f = g / h}
  mul_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h0, ho, rfl⟩ ⟨g', hg', h', hh', h_step_51736, ho', rfl⟩
    exact ⟨g * g', B.mul_mem hg hg', h * h', B.mul_mem hh hh', mul_ne_zero h0 h_step_51736,
      by rw [hM k F P h h' h0 h_step_51736, ho, ho', add_zero], by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h0, ho, rfl⟩ ⟨g', hg', h', hh', h_step_51736, ho', rfl⟩
    exact ⟨g * h' + h * g', B.add_mem (B.mul_mem hg hh') (B.mul_mem hh hg'), h * h',
      B.mul_mem hh hh', mul_ne_zero h0 h_step_51736, by rw [hM k F P h h' h0 h_step_51736, ho, ho', add_zero],
      by rw [div_add_div _ _ h0 h_step_51736]⟩
  algebraMap_mem' c := ⟨algebraMap k F c, B.algebraMap_mem c, 1, B.one_mem, one_ne_zero,
    P.aux_lem_603 hM, by rw [div_one]⟩

private theorem iff_of_subalgebra_lem {hM : auxDef_6758} {P : aux_sym_9762 k F} {B : Subalgebra k F} {f : F} :
    f ∈ aux_decl_951 hM P B ↔ ∃ g ∈ B, ∃ h ∈ B, h ≠ 0 ∧ P.aux_sym_61 h = 0 ∧ f = g / h := Iff.rfl

private def AuxNs4200 (L : Subalgebra k F) (s f : F) : Prop :=
  ∃ κ : k, ∃ f₁ ∈ L, f = algebraMap k F κ + s * f₁

omit [AuxNs699 k F] in
private theorem AuxNs4200.const (L : Subalgebra k F) (s : F) (κ : k) :
    AuxNs4200 L s (algebraMap k F κ) :=
  ⟨κ, 0, L.zero_mem, by rw [mul_zero, add_zero]⟩

omit [AuxNs699 k F] in
private theorem AuxNs4200.add {L : Subalgebra k F} {s f g : F} (hf : AuxNs4200 L s f)
    (hg : AuxNs4200 L s g) : AuxNs4200 L s (f + g) := by
  obtain ⟨κ, f₁, hf₁, rfl⟩ := hf
  obtain ⟨ι, g₁, hg₁, rfl⟩ := hg
  exact ⟨κ + ι, f₁ + g₁, L.add_mem hf₁ hg₁, by rw [map_add]; ring⟩

omit [AuxNs699 k F] in
private theorem AuxNs4200.mul {L : Subalgebra k F} {s f g : F} (hs : s ∈ L) (hf : AuxNs4200 L s f)
    (hg : AuxNs4200 L s g) : AuxNs4200 L s (f * g) := by
  obtain ⟨κ, f₁, hf₁, rfl⟩ := hf
  obtain ⟨ι, g₁, hg₁, rfl⟩ := hg
  refine ⟨κ * ι, algebraMap k F κ * g₁ + algebraMap k F ι * f₁ + s * f₁ * g₁, ?_,
    by rw [map_mul]; ring⟩
  exact L.add_mem (L.add_mem (L.mul_mem (L.algebraMap_mem κ) hg₁)
    (L.mul_mem (L.algebraMap_mem ι) hf₁)) (L.mul_mem (L.mul_mem hs hf₁) hg₁)

private theorem of_poly_alg_hom_lem_3 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    (P : aux_sym_9762 k F) {x y s : F} {c b : k} (hx : P.aux_decl_218 0 x) (hy : P.aux_decl_218 0 y)
    (hsx : x = algebraMap k F c + s) (hs1 : P.aux_decl_218 1 s) (hs0 : s ≠ 0)
    (hyb : P.aux_decl_218 1 (y - algebraMap k F b)) (p : F[X])
    (hp : ∀ n, ∃ g ∈ Algebra.adjoin k ({x} : Set F), ∃ h ∈ Algebra.adjoin k ({x} : Set F),
      h ≠ 0 ∧ P.aux_sym_61 h = 0 ∧ p.coeff n = g / h)
    (hpy : p.eval y = 0) (aux_sym_6653 : (derivative p).eval y ≠ 0)
    (hd : P.aux_sym_61 ((derivative p).eval y) = 0) {f : F} (hf : f ∈ Algebra.adjoin k ({x, y} : Set F))
    (aux_sym_706 : f ≠ 0) : P.aux_sym_61 s ∣ P.aux_sym_61 f := by
  set B := Algebra.adjoin k ({x, y} : Set F) with hB
  set L := aux_decl_951 hM P B with hL
  have hxB : x ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
  have h_step_17361 : y ∈ B := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have hXB : Algebra.adjoin k ({x} : Set F) ≤ B :=
    Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have h_step_49886 : ∀ g ∈ B, P.aux_decl_218 0 g := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with h | h
      · rw [h]; exact hx
      · rw [Set.mem_singleton_iff.mp h]; exact hy
    | algebraMap r => exact P.aux_sym_1816 hC r
    | add a b _ _ ha hb => exact hA k F P 0 a b ha hb
    | mul a b _ _ ha hb => simpa using P.aux_sym_1014 hM ha hb
  have h_step_36402 : ∀ g ∈ L, P.aux_decl_218 0 g := by
    intro g hg
    obtain ⟨g', hg', h, _, h0, ho, rfl⟩ := iff_of_subalgebra_lem.mp hg
    by_cases hg0 : g' = 0
    · exact Or.inl (by rw [hg0, zero_div])
    · exact Or.inr (by rw [P.aux_eq_lem_10546 hM hg0 h0, ho, sub_zero]; exact (h_step_49886 g' hg').resolve_left hg0)
  have h_step_27164 : ∀ g ∈ B, g ∈ L := fun g hg =>
    iff_of_subalgebra_lem.mpr ⟨g, hg, 1, B.one_mem, one_ne_zero, P.aux_lem_603 hM, (div_one g).symm⟩
  have hinv : ∀ g ∈ L, g ≠ 0 → P.aux_sym_61 g = 0 → g⁻¹ ∈ L := by
    intro g hg hg0 h_step_46016
    obtain ⟨g', hg', h, hh, h0, ho, rfl⟩ := iff_of_subalgebra_lem.mp hg
    have h_step_12876 : g' ≠ 0 := by rintro rfl; simp at hg0
    refine iff_of_subalgebra_lem.mpr ⟨h, hh, g', hg', h_step_12876, ?_, by rw [inv_div]⟩
    rw [P.aux_eq_lem_10546 hM h_step_12876 h0, ho, sub_zero] at h_step_46016
    exact h_step_46016
  have hsL : s ∈ L := h_step_27164 s (by
    rw [show s = x - algebraMap k F c by rw [hsx]; ring]
    exact B.sub_mem hxB (B.algebraMap_mem c))
  have h_step_43002 : ∀ g h, AuxNs4200 L s g → AuxNs4200 L s h → h ∈ L → h ≠ 0 → P.aux_sym_61 h = 0 →
      AuxNs4200 L s (g / h) := by
    rintro _ _ ⟨γ, g₁, hg₁, rfl⟩ ⟨η, h₁, hh₁, rfl⟩ h_step_946 aux_sym_8602 h_step_5250
    have hη : η ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_add] at aux_sym_8602 h_step_5250
      rcases P.aux_sym_1014 hM hs1 (h_step_36402 h₁ hh₁) with h | h
      · exact aux_sym_8602 h
      · omega
    have h_step_56099 : algebraMap k F η ≠ 0 := (_root_.map_ne_zero _).mpr hη
    refine ⟨γ / η, algebraMap k F η⁻¹ * (algebraMap k F η * g₁ - algebraMap k F γ * h₁) *
      (algebraMap k F η + s * h₁)⁻¹, ?_, ?_⟩
    · exact L.mul_mem (L.mul_mem (L.algebraMap_mem _) (L.sub_mem (L.mul_mem
        (L.algebraMap_mem _) hg₁) (L.mul_mem (L.algebraMap_mem _) hh₁))) (hinv _ h_step_946 aux_sym_8602 h_step_5250)
    · rw [map_div₀, map_inv₀]
      field_simp
      ring
  have h_step_5457 : ∀ g, AuxNs4200 L s g → P.aux_decl_218 1 g → ∃ g₁ ∈ L, g = s * g₁ := by
    rintro _ ⟨κ, g₁, hg₁, rfl⟩ hg
    have h1 : P.aux_decl_218 1 (algebraMap k F κ) := by
      have := P.aux_sym_3675 hM hA hg (by simpa using P.aux_sym_1014 hM hs1 (h_step_36402 g₁ hg₁))
      simpa using this
    rw [P.eq_zero_of_alg_hom_lem_28 hC h1, map_zero, zero_add]
    exact ⟨g₁, hg₁, rfl⟩
  have hxA : AuxNs4200 L s x := ⟨c, 1, L.one_mem, by rw [hsx, mul_one]⟩
  have hX : ∀ g ∈ Algebra.adjoin k ({x} : Set F), AuxNs4200 L s g := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem a ha => rw [Set.mem_singleton_iff.mp ha]; exact hxA
    | algebraMap r => exact AuxNs4200.const L s r
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => exact ha.mul hsL hb
  have aux_sym_10160 : ∀ n, p.coeff n ∈ L := by
    intro n
    obtain ⟨g, hg, h, hh, h0, ho, he⟩ := hp n
    exact iff_of_subalgebra_lem.mpr ⟨g, hXB hg, h, hXB hh, h0, ho, he⟩
  have h_step_54585 : ∀ n, AuxNs4200 L s (p.coeff n) := by
    intro n
    obtain ⟨g, hg, h, hh, h0, ho, he⟩ := hp n
    rw [he]
    exact h_step_43002 g h (hX g hg) (hX h hh) (h_step_27164 h (hXB hh)) h0 ho
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p).mp
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap L F) p).mpr fun n =>
      Set.mem_range.mpr ⟨⟨p.coeff n, aux_sym_10160 n⟩, rfl⟩)
  have h_step_2030 : ∀ (r : L[X]) (a : L), algebraMap L F (r.eval a) =
      (r.map (algebraMap L F)).eval (algebraMap L F a) := fun r a => by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  set aux_sym_10031 : L := ⟨y, h_step_27164 y h_step_17361⟩
  set bL : L := algebraMap k L b
  set N := q /ₘ (X - C bL)
  have aux_sym_2075 : q = C (q.eval bL) + (X - C bL) * N := by
    have := Polynomial.modByMonic_add_div q (X - C bL)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at this
    exact this.symm
  have aux_sym_4735 : q.eval aux_sym_10031 = q.eval bL + (aux_sym_10031 - bL) * N.eval aux_sym_10031 := by
    conv_lhs => rw [aux_sym_2075]
    simp
  have aux_sym_2947 : (derivative q).eval aux_sym_10031 = N.eval aux_sym_10031 + (aux_sym_10031 - bL) * (derivative N).eval aux_sym_10031 := by
    conv_lhs => rw [aux_sym_2075]
    simp [derivative_mul]
  have aux_sym_8175 : algebraMap L F aux_sym_10031 = y := rfl
  have hbF : algebraMap L F bL = algebraMap k F b := rfl
  have h_step_31961 : algebraMap L F (q.eval aux_sym_10031) = 0 := by rw [h_step_2030, hq, aux_sym_8175, hpy]
  have h_step_8192 : algebraMap L F ((derivative q).eval aux_sym_10031) = (derivative p).eval y := by
    rw [h_step_2030, ← Polynomial.derivative_map, hq, aux_sym_8175]
  set r := algebraMap L F (q.eval bL) with hr
  set n₀ := algebraMap L F (N.eval aux_sym_10031) with hn₀
  set n₁ := algebraMap L F ((derivative N).eval aux_sym_10031) with hn₁
  have h_step_31952 : n₀ ∈ L := (N.eval aux_sym_10031).2
  have h_step_38830 : n₁ ∈ L := ((derivative N).eval aux_sym_10031).2
  have aux_sym_2568 : 0 = r + (y - algebraMap k F b) * n₀ := by
    rw [← h_step_31961, aux_sym_4735, map_add, map_mul, map_sub, aux_sym_8175, hbF]
  have aux_sym_4641 : (derivative p).eval y = n₀ + (y - algebraMap k F b) * n₁ := by
    rw [← h_step_8192, aux_sym_2947, map_add, map_mul, map_sub, aux_sym_8175, hbF]
  have h_step_11615 : AuxNs4200 L s r := by
    have : r = p.eval (algebraMap k F b) := by rw [hr, h_step_2030, hq, hbF]
    rw [this, Polynomial.eval_eq_sum_range]
    refine Finset.sum_induction _ (AuxNs4200 L s) (fun a b ha hb => ha.add hb)
      (by simpa using AuxNs4200.const L s 0) fun i _ => (h_step_54585 i).mul hsL ?_
    rw [← map_pow]
    exact AuxNs4200.const L s _
  have h_step_43075 : n₀ ≠ 0 ∧ P.aux_sym_61 n₀ = 0 := by
    by_contra hcon
    have h1 : P.aux_decl_218 1 n₀ := by
      rcases h_step_36402 n₀ h_step_31952 with h | h
      · exact Or.inl h
      · by_cases h0 : n₀ = 0
        · exact Or.inl h0
        · exact Or.inr (by have := not_and.mp hcon h0; omega)
    have h2 : P.aux_decl_218 1 ((derivative p).eval y) := by
      rw [aux_sym_4641]
      exact hA k F P 1 _ _ h1 (by simpa using P.aux_sym_1014 hM hyb (h_step_36402 n₁ h_step_38830))
    rcases h2 with h | h
    · exact aux_sym_6653 h
    · omega
  have hr1 : P.aux_decl_218 1 r := by
    have : r = -((y - algebraMap k F b) * n₀) := by linear_combination -aux_sym_2568
    rw [this]
    exact P.aux_sym_7075 hM (by simpa using P.aux_sym_1014 hM hyb (h_step_36402 n₀ h_step_31952))
  obtain ⟨w, h_step_10583, hw⟩ := h_step_5457 r h_step_11615 hr1
  have hyA : AuxNs4200 L s y := by
    refine ⟨b, -(w * n₀⁻¹), L.neg_mem (L.mul_mem h_step_10583 (hinv n₀ h_step_31952 h_step_43075.1 h_step_43075.2)), ?_⟩
    have h1 : (y - algebraMap k F b) * n₀ = -(s * w) := by linear_combination -aux_sym_2568 - hw
    calc y = algebraMap k F b + (y - algebraMap k F b) * n₀ * n₀⁻¹ := by
          rw [mul_inv_cancel_right₀ h_step_43075.1]; ring
      _ = _ := by rw [h1]; ring
  have hBA : ∀ g ∈ B, AuxNs4200 L s g := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with h | h
      · rw [h]; exact hxA
      · rw [Set.mem_singleton_iff.mp h]; exact hyA
    | algebraMap r => exact AuxNs4200.const L s r
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => exact ha.mul hsL hb
  have h_step_32148 : ∀ g ∈ L, AuxNs4200 L s g := by
    intro g hg
    obtain ⟨g', hg', h, hh, h0, ho, rfl⟩ := iff_of_subalgebra_lem.mp hg
    exact h_step_43002 g' h (hBA g' hg') (hBA h hh) (h_step_27164 h hh) h0 ho
  have hdvd : ∀ n : ℕ, ∀ g ∈ L, g ≠ 0 → P.aux_sym_61 g = n → P.aux_sym_61 s ∣ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro g h_step_54951 hg0 hgn
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact dvd_zero _
      obtain ⟨g₁, hg₁, rfl⟩ := h_step_5457 g (h_step_32148 g h_step_54951) (Or.inr (by omega))
      have h_step_28229 : g₁ ≠ 0 := right_ne_zero_of_mul hg0
      have h_step_26621 := hM k F P s g₁ hs0 h_step_28229
      have hpos := (h_step_36402 g₁ hg₁).resolve_left h_step_28229
      have hs := hs1.resolve_left hs0
      have := ih (P.aux_sym_61 g₁).toNat (by omega) g₁ hg₁ h_step_28229 (by omega)
      rw [Int.toNat_of_nonneg hpos] at this
      rw [← hgn, h_step_26621]
      exact dvd_add dvd_rfl this
  have hpos := (h_step_49886 f hf).resolve_left aux_sym_706
  have := hdvd (P.aux_sym_61 f).toNat f (h_step_27164 f hf) aux_sym_706 (by omega)
  rwa [Int.toNat_of_nonneg hpos] at this

theorem aux_lem_22833 : auxDef_13525 := by
  intro aux_sym_5944 h_step_49761 h_step_10826 h_step_15213 _ hM hA hC hR hP k F _ _ _ _ Φ
  have h_step_25907 : AuxNs699 k F := inferInstance
  have := h_step_25907.fld_2218
  set x := Φ.x with h_step_5469
  have hnc : ∀ c : k, x ≠ algebraMap k F c := by
    intro c h
    have := Φ.hD
    rw [← h_step_5469, h, Derivation.map_algebraMap] at this
    exact zero_ne_one this
  set K := IntermediateField.adjoin k ({x} : Set F) with hK
  have : FiniteDimensional K F := (h_step_49761 k F x hnc).1
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨y, hy⟩ := Field.exists_primitive_element K F
  have hgen : ∀ f : F, ∃ r ∈ Algebra.adjoin k ({x, y} : Set F),
      ∃ t ∈ Algebra.adjoin k ({x, y} : Set F), f = r / t := by
    intro f
    rw [← IntermediateField.mem_adjoin_iff_div, ← IntermediateField.adjoin_simple_adjoin_simple,
      hy]
    simp
  have hint : IsIntegral K y := IsIntegral.of_finite K y
  set p : F[X] := (minpoly K y).map (algebraMap K F) with h_step_12248
  have hpy : p.eval y = 0 := by
    rw [h_step_12248, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have aux_sym_6653 : (derivative p).eval y ≠ 0 := by
    rw [h_step_12248, Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (Irreducible.separable (minpoly.irreducible hint)).aeval_derivative_ne_zero
      (minpoly.aeval K y)
  have h_step_36023 : ∀ n, ∃ g ∈ Algebra.adjoin k ({x} : Set F), ∃ h ∈ Algebra.adjoin k ({x} : Set F),
      h ≠ 0 ∧ p.coeff n = g / h := by
    intro n
    have hmem : p.coeff n ∈ K := by
      rw [h_step_12248, Polynomial.coeff_map]
      exact ((minpoly K y).coeff n).2
    obtain ⟨g, hg, h, hh, he⟩ := IntermediateField.mem_adjoin_iff_div.mp hmem
    by_cases h0 : h = 0
    · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero,
        by rw [he, h0, div_zero, zero_div]⟩
    · exact ⟨g, hg, h, hh, h0, he⟩
  choose aux_sym_7757 h_step_26496 hN hhN aux_sym_6804 hNe using h_step_36023
  have hfin : ({P : aux_sym_9762 k F | ¬ P.aux_decl_218 0 x} ∪ {P | ¬ P.aux_decl_218 0 y} ∪
      {P | P.aux_sym_61 ((derivative p).eval y) ≠ 0} ∪
      ⋃ n ∈ Finset.range (p.natDegree + 1), {P : aux_sym_9762 k F | P.aux_sym_61 (hN n) ≠ 0}).Finite :=
    (((aux_lem_8206 aux_sym_5944 x).union (aux_lem_8206 aux_sym_5944 y)).union
      (aux_sym_5944 k F _ aux_sym_6653)).union
      (Set.Finite.biUnion (Finset.finite_toSet _) fun n _ => aux_sym_5944 k F (hN n) (aux_sym_6804 n))
  refine hfin.subset fun P hsupp => ?_
  by_contra h_step_21078
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_not, not_exists,
    Finset.mem_range] at h_step_21078
  obtain ⟨⟨⟨hxP, h_step_49800⟩, hdP⟩, h_step_208⟩ := h_step_21078
  apply hsupp
  obtain ⟨c, hc⟩ := alg_hom_exists_lem_12 hM hA hC h_step_15213 hP P hxP
  obtain ⟨b, hb⟩ := alg_hom_exists_lem_12 hM hA hC h_step_15213 hP P h_step_49800
  have hs0 : x - algebraMap k F c ≠ 0 := sub_ne_zero.mpr (hnc c)
  have h_step_6730 : ∀ n, ∃ g ∈ Algebra.adjoin k ({x} : Set F),
      ∃ h ∈ Algebra.adjoin k ({x} : Set F), h ≠ 0 ∧ P.aux_sym_61 h = 0 ∧ p.coeff n = g / h := by
    intro n
    by_cases hn : n < p.natDegree + 1
    · exact ⟨aux_sym_7757 n, h_step_26496 n, hN n, hhN n, aux_sym_6804 n, h_step_208 n hn, hNe n⟩
    · refine ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, P.aux_lem_603 hM, ?_⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_div]
  have hdvd : ∀ f ∈ Algebra.adjoin k ({x, y} : Set F), f ≠ 0 →
      P.aux_sym_61 (x - algebraMap k F c) ∣ P.aux_sym_61 f := fun f hf aux_sym_706 =>
    of_poly_alg_hom_lem_3 hM hA hC P hxP h_step_49800 (by ring) hc hs0 hb p h_step_6730 hpy aux_sym_6653 hdP hf aux_sym_706
  have hz := P.aux_eq_lem_12895 hP
  have h_step_18726 := P.aux_ne_zero_lem_266 hP
  obtain ⟨r, hr, t, ht, aux_sym_1417⟩ := hgen P.aux_sym_350
  have aux_sym_9449 : t ≠ 0 := by rintro rfl; rw [div_zero] at aux_sym_1417; exact h_step_18726 aux_sym_1417
  have hr0 : r ≠ 0 := by rintro rfl; rw [zero_div] at aux_sym_1417; exact h_step_18726 aux_sym_1417
  have he1 : P.aux_sym_61 (x - algebraMap k F c) = 1 := by
    have hd : P.aux_sym_61 (x - algebraMap k F c) ∣ 1 := by
      rw [← hz, aux_sym_1417, P.aux_eq_lem_10546 hM hr0 aux_sym_9449]
      exact dvd_sub (hdvd r hr hr0) (hdvd t ht aux_sym_9449)
    have hpos : 0 ≤ P.aux_sym_61 (x - algebraMap k F c) := by
      have := hc.resolve_left hs0
      omega
    exact Int.eq_one_of_dvd_one hpos hd
  have hDs : Φ.D (x - algebraMap k F c) = 1 := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
    exact Φ.hD
  have aux_sym_989 : ∀ (E : Derivation k F F) (c : k), (E.restrictScalars ℤ) (algebraMap k F c) =
      algebraMap k F ((0 : Derivation ℤ k k) c) := fun E c => by simp
  have hpres : ∀ f ∈ P.R, Φ.D f ∈ P.R := fun f hf =>
    ((h_step_10826 k F P _ (Φ.D.restrictScalars ℤ) 0 he1 (aux_sym_989 Φ.D)).1.mpr
      (by simp [hDs])) f hf
  have h_step_27280 : P.aux_sym_350 ∈ P.R := (hR k F P _).mpr (Or.inr (by rw [hz]; norm_num))
  have hxR : x ∈ P.R := (hR k F P _).mpr hxP
  have hDz : P.aux_decl_218 0 (Φ.D P.aux_sym_350) := (hR k F P _).mp (hpres _ h_step_27280)
  show -(P.aux_sym_61 (Φ.D P.aux_sym_350)) = 0
  by_cases hD0 : Φ.D P.aux_sym_350 = 0
  · rw [hD0, P.aux_sym_210, neg_zero]
  set E := (Φ.D P.aux_sym_350)⁻¹ • Φ.D with hE
  have h_step_4522 : E P.aux_sym_350 = 1 := by
    rw [hE, Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hD0]
  have h_step_9502 : E x = (Φ.D P.aux_sym_350)⁻¹ := by
    rw [hE, Derivation.smul_apply, smul_eq_mul, h_step_5469, Φ.hD, mul_one]
  have h_step_35728 : ∀ f ∈ P.R, E f ∈ P.R := fun f hf =>
    ((h_step_10826 k F P _ (E.restrictScalars ℤ) 0 hz (aux_sym_989 E)).1.mpr
      (by simp [h_step_4522])) f hf
  have hinv : P.aux_decl_218 0 (Φ.D P.aux_sym_350)⁻¹ := by
    rw [← h_step_9502]
    exact (hR k F P _).mp (h_step_35728 x hxR)
  have h1 := hDz.resolve_left hD0
  have h2 := hinv.resolve_left (inv_ne_zero hD0)
  rw [P.aux_eq_lem_15486 hM hD0] at h2
  omega

end aux_sym_5167.AuxNs6291
