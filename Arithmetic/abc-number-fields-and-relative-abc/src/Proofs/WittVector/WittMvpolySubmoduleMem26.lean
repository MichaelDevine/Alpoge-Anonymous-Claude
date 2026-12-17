import Proofs.WittVector.WittMvpolySubmoduleDefs6
import Proofs.WittVector.WittMvpolyLocalization3

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs793
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10058
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxNs69
open aux_sym_5167.V.aux_sym_309.AuxNs3557 aux_sym_5167.aux_sym_10678.AuxNs2143

variable {p : ℕ} [Fact p.Prime]

theorem mem_of_mvpoly_lem_97 {ι : Type} {n : ℕ} (hn : 0 < n) (F : MvPolynomial ι (aux_sym_7932 p)) :
    aux_sym_2528 p (fun _ : ι => n) (aux_sym_7932 p) F ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 F.totalDegree := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using mvpoly_mem_lem_6 (p := p) (K := aux_sym_7932 p) m F 1 1 zero_le_one
      (fun _ _ => le_rfl)

theorem coeff_of_mvpoly_lem {α : Type} {n : ℕ} (hn : 0 < n) (P : MvPolynomial α (AuxNs265 p)) :
    (wittMvpolyRingHomDef p (aux_sym_7932 p) (aux_sym_3790 p (fun _ : α => n) (aux_sym_7932 p)) P).coeff 0 ^ p ^ (n - 1) =
      aux_sym_2528 p (fun _ : α => n) (aux_sym_7932 p) (map (wittRingHomDef_5 (aux_sym_7932 p) (n - 1)) P) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := witt_eval_of_mvpoly_lem_4 (p := p) (K := aux_sym_7932 p) m (id : α → α) P
  rw [rename_id, coeff_eq_of_witt_lem_30] at h
  rw [Nat.add_sub_cancel]
  exact h

theorem witt_eval_mem_of_mvpoly_lem {α β κ : Type} {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (den : MvPolynomial α (AuxNs265 p))
    (num : β → MvPolynomial α (AuxNs265 p)) (ρ : κ → MvPolynomial α (AuxNs265 p)) :
    aux_sym_2528 p (fun _ : (α ⊕ β) ⊕ Bool => n) (aux_sym_7932 p) (X (.inr true)) -
            (1 + aux_sym_2528 p (fun _ : (α ⊕ β) ⊕ Bool => n) (aux_sym_7932 p) (X (.inr false)) *
              aux_sym_2528 p (fun _ : (α ⊕ β) ⊕ Bool => n) (aux_sym_7932 p)
                (rename (Sum.inl ∘ Sum.inl) (map (wittRingHomDef_5 (aux_sym_7932 p) (n - 1)) den))) ∈
      aux_sym_8787 p (aux_sym_7932 p) n k (fun i => eval₂ (WittVector.map C)
          (aux_sym_3790 p (fun _ : (α ⊕ β) ⊕ Bool => n) (aux_sym_7932 p))
        (mvpolyOptionDef_24 den num ρ i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := witt_eval_mem_of_mvpoly_lem_2 (p := p) (K := aux_sym_7932 p) m k hk (mvpolyOptionDef_24 den num ρ) (fun _ => id) none
  simp only [mvpolyOptionDef_24, rename_id, map_sub, map_add, map_one, map_mul, map_X, map_rename] at h
  rw [Nat.add_sub_cancel]
  exact h

theorem split {R : Type} [CommRing R] (B S C U w D : R) (E g : ℕ) (h1 : (1 - U) * S = 1 - U ^ g)
    (h2 : 1 - (1 - U ^ g) ^ E = U ^ g * C) :
    B = D ^ E * B * (S ^ E * w ^ E) + ((1 - U) ^ E - (w * D) ^ E) * (S ^ E * B) + U ^ g *
        (C * B) := by
  have h_step_4209 : (1 - U) ^ E * S ^ E = (1 - U ^ g) ^ E := by rw [← mul_pow, h1]
  linear_combination (-B) * h_step_4209 + B * h2

end AuxNs69

namespace AuxStruct29
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : AuxStruct29 p α β κ)

open aux_sym_5167.V.aux_sym_309.AuxNs3557 aux_sym_5167.aux_sym_10678.AuxNs2143 AuxNs69 in
theorem aux_mem_lem_1223 {j E K : ℕ} (hj : j % 3 ≠ 1) (hE : E ≤ D.c) (hK : K ≤ 2 * D.c ^ 2)
    {B : AuxNs536 (aux_sym_7932 p) D.n ((α ⊕ β) ⊕ Bool)} (hB : B ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 D.c)
    (h_step_10698 : B ∈ submoduleDef_45 p _ (aux_sym_7932 p) D.τ D.c)
    (h : D.aux_sym_8958 D.coeffDef_34 ^ E * B ∈ (D.aux_sym_8607 j ⊔ D.submoduleDef_32) * submoduleDef_45 p _ (aux_sym_7932 p) 1 K) :
    B ∈ D.aux_sym_8607 (j + 1) := by
  classical
  have h_step_8279 := D.aux_le_lem_4077
  have h_step_54076 := D.aux_le_lem_3655
  have h_step_16341 : D.N + 1 ≤ D.c := by
    have h0 := D.aux_le_lem_9225
    have h1 : D.N + 1 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.auxDef_2926 + D.n * D.N + D.N +
        1 := by omega
    exact h1.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos D.t)).trans h0)
  have hn := D.aux_sym_974
  have aux_sym_6640 : 1 ≤ D.k' := by nlinarith
  have h_step_34457 : (4 : ℝ) ≤ D.c := by exact_mod_cast h_step_8279
  have h_step_35197 : 4 * (D.c : ℝ) ^ 2 ≤ D.k' := by exact_mod_cast h_step_54076
  have h_step_6700 : (E : ℝ) ≤ D.c := by exact_mod_cast hE
  have h_step_11496 : (K : ℝ) ≤ 2 * (D.c : ℝ) ^ 2 := by exact_mod_cast hK
  have h_step_42370 : (D.N : ℝ) + 1 ≤ D.c := by exact_mod_cast h_step_16341
  have h_step_4308 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have aux_sym_6804 : (0 : ℝ) ≤ D.N := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  set aux_sym_6835 := aux_sym_2528 p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (aux_sym_7932 p) (X (.inr true)) with h_step_35108
  set aux_sym_1303 := aux_sym_2528 p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (aux_sym_7932 p) (X (.inr false)) with hab
  set g := D.c + 1 with hg
  set S := ∑ i ∈ Finset.range g, aux_sym_6835 ^ i with hS
  set C := ∑ i ∈ Finset.range E, (1 - aux_sym_6835 ^ g) ^ i with hC
  have h_step_46571 : D.aux_sym_8958 D.coeffDef_34 = aux_sym_2528 p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (aux_sym_7932 p)
      (rename (Sum.inl ∘ Sum.inl) (map (wittRingHomDef_5 (aux_sym_7932 p) (D.n - 1)) D.den)) := by
    rw [aux_sym_8958, coeffDef_34, coeff_of_mvpoly_lem hn]
    exact (D.aux_sym_6574 _ (Sum.inl_injective.comp Sum.inl_injective)).2.2.2.1 _
  have hrel : aux_sym_6835 - (1 + aux_sym_1303 * D.aux_sym_8958 D.coeffDef_34) ∈ D.submoduleDef_32 := by
    rw [h_step_46571]
    exact witt_eval_mem_of_mvpoly_lem hn aux_sym_6640 D.den D.num D.ρ
  have hX1 : ∀ l, aux_sym_2528 p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (aux_sym_7932 p) (X l) ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 1 :=
      fun l => by
    simpa using mem_of_mvpoly_lem_97 (p := p) hn (X l : MvPolynomial ((α ⊕ β) ⊕ Bool) (aux_sym_7932 p))
  have hDN : D.aux_sym_8958 D.coeffDef_34 ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 D.N := by
    rw [h_step_46571]
    refine aux_le_lem_9650 ?_ (mem_of_mvpoly_lem_97 hn _)
    exact_mod_cast (totalDegree_rename_le _ _).trans ((mvpoly_le_of_ring_hom_lem_4 _ D.den).trans D.mvpoly_fld_7)
  have hUg : aux_sym_6835 ^ g ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 g := by
    simpa using aux_mem_lem_1507 (hX1 (.inr true)) g
  have h_step_52683 : S ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 g := by
    refine Submodule.sum_mem _ fun i hi => aux_le_lem_9650 ?_ (aux_mem_lem_1507 (hX1 (.inr true)) i)
    have : (i : ℝ) ≤ g := by exact_mod_cast (Finset.mem_range.1 hi).le
    linarith
  have h_step_21196 : C ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (E * g) := by
    have hY : 1 - aux_sym_6835 ^ g ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 g := sub_mem (aux_mem_lem_2416 (by positivity)) hUg
    refine Submodule.sum_mem _ fun i hi => aux_le_lem_9650 ?_ (aux_mem_lem_1507 hY i)
    have : (i : ℝ) ≤ E := by exact_mod_cast (Finset.mem_range.1 hi).le
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h1U : 1 - aux_sym_6835 ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 D.c :=
    sub_mem (aux_mem_lem_2416 (by positivity)) (aux_le_lem_9650 (by linarith) (hX1 _))
  have h_step_37703 : -aux_sym_1303 * D.aux_sym_8958 D.coeffDef_34 ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 D.c :=
    aux_le_lem_9650 (by linarith) (aux_sym_3570 (neg_mem (hX1 (.inr false))) hDN)
  have h_step_52882 : ((g : ℕ) : ℝ) = D.c + 1 := by rw [hg]; push_cast; ring
  have e1 : (1 - aux_sym_6835) * S = 1 - aux_sym_6835 ^ g := by
    have := geom_sum_mul aux_sym_6835 g
    linear_combination (-1 : AuxNs536 (aux_sym_7932 p) D.n ((α ⊕ β) ⊕ Bool)) * this
  have e2 : 1 - (1 - aux_sym_6835 ^ g) ^ E = aux_sym_6835 ^ g * C := by
    have := geom_sum_mul (1 - aux_sym_6835 ^ g) E
    rw [← hC] at this
    linear_combination this
  have aux_sym_7039 : D.aux_sym_195 j = .inr true := by simp [aux_sym_195, hj]
  have hex : D.aux_sym_10904 j = D.c + 1 := by simp [aux_sym_10904, hj]
  have aux_sym_7917 : D.bound j = D.c := by simp [bound, hj]
  unfold aux_sym_8607 wittMvpolySubmoduleDef_24
  refine aux_sym_5167.aux_sym_10678.AuxNs2143.mem_of_submodule_lem_63 (aux_le_lem_9650 ?_ hB) (by rw [aux_sym_7917]; exact h_step_10698) fun _ => ?_
  · have : (D.c : ℝ) ≤ 4 * (D.c : ℝ) ^ 2 := by nlinarith
    linarith
  show B ∈ (Submodule.span (aux_sym_7932 p) {aux_sym_2528 p _ (aux_sym_7932 p) (X (D.aux_sym_195 j)) ^ D.aux_sym_10904 j} ⊔ D.submoduleDef_32 ⊔
      D.aux_sym_8607 j) *
    submoduleDef_45 p _ (aux_sym_7932 p) 1 D.k'
  rw [aux_sym_7039, hex, split B S C aux_sym_6835 (-aux_sym_1303) (D.aux_sym_8958 D.coeffDef_34) E g e1 e2]
  refine add_mem (add_mem ?_ ?_) ?_
  ·
    have h3 := mem_of_submodule_lem_61 h (aux_sym_3570 (aux_mem_lem_1507 h_step_52683 E) (aux_mem_lem_1507 (neg_mem (hX1 (.inr false))) E))
    refine mem_of_submodule_lem_71 (sup_le le_sup_right (le_sup_right.trans le_sup_left)) ?_ h3
    rw [h_step_52882]
    nlinarith
  ·
    have hxy : (1 - aux_sym_6835) - -aux_sym_1303 * D.aux_sym_8958 D.coeffDef_34 ∈ D.submoduleDef_32 := by
      have := neg_mem hrel
      convert this using 1
      ring
    have h3 := mem_of_submodule_lem_61 (aux_mem_lem_1730 (by positivity) h1U h_step_37703 hxy E)
        (aux_sym_3570 (aux_mem_lem_1507 h_step_52683 E) hB)
    refine mem_of_submodule_lem_71 (le_sup_right.trans le_sup_left) ?_ h3
    rw [h_step_52882]
    nlinarith
  ·
    have hCB := aux_sym_3570 h_step_21196 hB
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _))) (aux_le_lem_9650 ?_ hCB)
    rw [h_step_52882]
    nlinarith

end AuxStruct29
end aux_sym_5167.AuxNs1036.AuxNs793

end

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs793
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.AuxNs243

section Helpers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

theorem aux_mem_lem_1404 : (1 : AuxNs536 K n ι) ∈ submoduleDef_45 p (fun _ : ι => n) K 1 0 := by
  simpa using aux_mem_lem_1507 (p := p) (zero_mem (submoduleDef_45 p (fun _ : ι => n) K 1 0)) 0

def localizationAlgHomDef_6 (d : AuxNs536 K n ι) (hd : d ≠ 0) (lam : ℝ) : aux_sym_6310.aux_sym_6440 (FractionRing (AuxNs536 K n ι)) where
  F x :=
    { carrier := {y | ∃ B ∈ submoduleDef_45 p (fun _ : ι => n) K 1 (lam * x),
        algebraMap _ (FractionRing (AuxNs536 K n ι)) d ^ x * y = algebraMap _ _ B}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := by
        rintro a b ⟨B, hB, h⟩ ⟨B', hB', h'⟩
        exact ⟨B + B', add_mem hB hB', by rw [mul_add, h, h', map_add]⟩
      neg_mem' := by
        rintro a ⟨B, hB, h⟩
        exact ⟨-B, neg_mem hB, by rw [mul_neg, h, map_neg]⟩ }
  one := ⟨1, by simpa using aux_mem_lem_1404 (p := p) (K := K) (n := n) (ι := ι), by simp⟩
  mul := by
    rintro x x' a b ⟨B, hB, h⟩ ⟨B', hB', h'⟩
    have hd' : algebraMap _ (FractionRing (AuxNs536 K n ι)) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
    refine ⟨B * B', ?_, ?_⟩
    · have := aux_sym_3570 hB hB'
      rw [show lam * ((x + x' : ℤ) : ℝ) = lam * x + lam * x' by push_cast; ring]
      exact this
    · rw [zpow_add₀ hd', map_mul, ← h, ← h']
      ring

theorem aux_mono_lem_22 (d : AuxNs536 K n ι) (hd : d ≠ 0) {lam : ℝ}
    (hdl : d ∈ submoduleDef_45 p (fun _ : ι => n) K 1 lam) : Monotone (localizationAlgHomDef_6 (p := p) d hd lam).F := by
  intro x x' hxx' y ⟨B, hB, h⟩
  have hd' : algebraMap _ (FractionRing (AuxNs536 K n ι)) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, x' = x + k := ⟨(x' - x).toNat, by omega⟩
  refine ⟨d ^ k * B, ?_, ?_⟩
  · have := aux_sym_3570 (aux_mem_lem_1507 hdl k) hB
    rw [show lam * ((x + k : ℤ) : ℝ) = k * lam + lam * x by push_cast; ring]
    exact this
  · rw [zpow_add₀ hd', zpow_natCast, map_mul, map_pow, ← h]
    ring

end Helpers

theorem of_prime_lem_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    wittLocalizationAlgHomDef p K n := by
  intro ι c aux_sym_4569 hn hD0 h_step_38058 E hE j hj
  have : CharP (FractionRing (AuxNs536 K n ι)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (AuxNs536 K n ι))).injective p
  set d : FractionRing (AuxNs536 K n ι) := algebraMap _ _ (aux_sym_4569.coeff 0) with h_step_42880
  have hd : d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hD0
  set lam : ℝ := c * p / p ^ n with h_step_54984
  have h_step_36023 : ∀ i < n, aux_sym_4569.coeff i ∈ submoduleDef_45 p (fun _ : ι => n) K 1 (lam * p ^ i) := fun i hi => by
    have := h_step_38058 i hi
    rw [show c * (p : ℝ) ^ (i + 1) / p ^ n = lam * p ^ i by rw [h_step_54984, pow_succ]; ring] at this
    exact this
  have hc0 : aux_sym_4569.coeff 0 ∈ submoduleDef_45 p (fun _ : ι => n) K 1 lam := by simpa using h_step_36023 0 hn
  have hm := aux_mono_lem_22 (p := p) (aux_sym_4569.coeff 0) hD0 hc0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set X : WittVector p (FractionRing (AuxNs536 K (m + 1) ι)) :=
    WittVector.teichmuller p d⁻¹ * WittVector.map (algebraMap _ _) aux_sym_4569 with h_step_33328
  have h_step_18364 : ∀ i, X.coeff i = d⁻¹ ^ p ^ i * algebraMap _ _ (aux_sym_4569.coeff i) := fun i => by
    rw [h_step_33328, aux_sym_6310.witt_coeff_eq_lem_31, WittVector.map_coeff]
  have h_step_54353 : X.coeff 0 = 1 := by rw [h_step_18364, pow_zero, pow_one, ← h_step_42880, inv_mul_cancel₀ hd]
  have hXR : aux_sym_6310.AuxNs5581 (localizationAlgHomDef_6 (p := p) (aux_sym_4569.coeff 0) hD0 lam) 0 m X := by
    intro i hi
    rcases i with _ | k
    · refine ⟨1, by simpa using aux_mem_lem_1404 (p := p) (K := K) (n := m + 1) (ι := ι), ?_⟩
      rw [h_step_54353]; simp
    · refine ⟨aux_sym_4569.coeff 0 ^ (k * p ^ (k + 1)) * aux_sym_4569.coeff (k + 1), ?_, ?_⟩
      · have := aux_sym_3570 (aux_mem_lem_1507 hc0 (k * p ^ (k + 1))) (h_step_36023 (k + 1) (by omega))
        rw [show lam * (((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1) : ℤ) =
          ((k * p ^ (k + 1) : ℕ) : ℝ) * lam + lam * (p : ℝ) ^ (k + 1) by push_cast; ring]
        exact this
      · rw [show ((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1) =
          ((k * p ^ (k + 1) + p ^ (k + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast, h_step_18364,
          ← h_step_42880, map_mul, map_pow, ← h_step_42880, pow_add]
        rw [show d ^ (k * p ^ (k + 1)) * d ^ p ^ (k + 1) * (d⁻¹ ^ p ^ (k + 1) *
            algebraMap _ _ (aux_sym_4569.coeff (k + 1))) = d ^ (k * p ^ (k + 1)) * (d * d⁻¹) ^ p ^ (k + 1) *
            algebraMap _ _ (aux_sym_4569.coeff (k + 1)) by ring, mul_inv_cancel₀ hd, one_pow, mul_one]
  have hY := (aux_sym_6310.AuxNs5581.pow hm hXR (p ^ m - 1)).toI hm
  have h_step_37732 : E * X = WittVector.teichmuller p d⁻¹ := by
    rw [h_step_33328, mul_comm E, mul_assoc, hE, mul_one]
  have aux_sym_6778 : WittVector.truncate (m + 1) E =
      WittVector.truncate (m + 1) (WittVector.teichmuller p d⁻¹ * X ^ (p ^ m - 1)) := by
    have h1 := aux_sym_6310.witt_eq_of_coeff_lem_2 (m := m) h_step_54353
    have hp : p ^ m - 1 + 1 = p ^ m :=
      Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
    calc WittVector.truncate (m + 1) E
        = WittVector.truncate (m + 1) E * WittVector.truncate (m + 1) (X ^ p ^ m) := by
          rw [h1, mul_one]
      _ = WittVector.truncate (m + 1) (E * X ^ p ^ m) := by rw [map_mul]
      _ = _ := by
        have h_step_55233 : X ^ p ^ m = X * X ^ (p ^ m - 1) := by rw [← pow_succ', hp]
        rw [h_step_55233, ← mul_assoc, h_step_37732]
  have h_step_4186 : E.coeff j = d⁻¹ ^ p ^ j * (X ^ (p ^ m - 1)).coeff j := by
    have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) aux_sym_6778
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, aux_sym_6310.witt_coeff_eq_lem_31] at this
    exact this
  obtain ⟨B, hB, h_step_54538⟩ := hY j (by omega)
  refine ⟨B, ?_, ?_⟩
  · refine aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hB a ha).trans ?_
    rw [h_step_54984]
    push_cast
    have hpj : (0 : ℝ) ≤ c * (p : ℝ) ^ (j + 1) / p ^ (m + 1) := by positivity
    have : c * (p : ℝ) / p ^ (m + 1) * (((0 : ℝ) + m) * (p : ℝ) ^ j) =
        m * (c * (p : ℝ) ^ (j + 1) / p ^ (m + 1)) := by rw [pow_succ (p : ℝ) j]; ring
    rw [this, show ((m : ℝ) + 1) * c * (p : ℝ) ^ (j + 1) / p ^ (m + 1) =
      ((m : ℝ) + 1) * (c * (p : ℝ) ^ (j + 1) / p ^ (m + 1)) by ring]
    nlinarith
  · rw [h_step_4186, ← h_step_54538, map_pow, ← h_step_42880,
      show ((0 : ℤ) + (m : ℤ)) * (p : ℤ) ^ j = ((m * p ^ j : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast,
      show (m + 1) * p ^ j = m * p ^ j + p ^ j by ring, pow_add]
    rw [show d ^ (m * p ^ j) * d ^ p ^ j * (d⁻¹ ^ p ^ j * (X ^ (p ^ m - 1)).coeff j) =
      d ^ (m * p ^ j) * (d * d⁻¹) ^ p ^ j * (X ^ (p ^ m - 1)).coeff j by ring, mul_inv_cancel₀ hd,
      one_pow, mul_one]

end aux_sym_5167.AuxNs1036.AuxNs793

end
