import Proofs.NumberField.NumberFieldMvpolyFinrank40
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly43
import Proofs.NumberField.NumberFieldMatrixFinrank26
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly54
import Proofs.NumberField.NumberFieldMatrixTrace3
import Proofs.Derivation.DerivationMvpolyPoly24
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly14
import Proofs.NumberField.NumberFieldPlaceFinset2
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem2
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem4
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly84
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe6
import Proofs.IntermediateField.IntermediateFieldMatrixRingHom2
import Proofs.IntermediateField.IntermediateFieldMatrixFinrankLe2
set_option autoImplicit false
noncomputable section
section
namespace aux_sym_9078.aux_sym_6397
open MvPolynomial aux_sym_9078.aux_sym_3096
theorem aux_lem_29847 : aux_sym_9078.aux_sym_6091.numberFieldFinrankLogDef_103 := fun _ hR => ⟨2, le_trans (by norm_num) hR, fun k _ _ => aux_sym_9078.aux_sym_6397.AuxNs3154.P.aux_sym_4887 k⟩
theorem aux_lem_19338 (H : aux_sym_7320) (h_step_44931 : aux_sym_5587) : derivationMvpolyFinsetDef_2 := by
  intro R₀ hR
  refine ⟨18, le_trans (by norm_num) hR, fun σ L _ _ _ _ T hT δ i₀ h1 h0 u X q Λ aux_sym_5471 hu hd hq hΛ hp => ?_⟩
  obtain ⟨p, -, pd, pm, pc⟩ := h_step_44931 σ L T hT u hu.1
  obtain ⟨s, hs⟩ : ∃ s, s = X ^ 4 := ⟨_, rfl⟩
  have s0 : 4 * (X * X) ≤ s := by
    rw [hs, show X ^ 4 = X * X * (X * X) by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul aux_sym_5471 aux_sym_5471)
  have x0 : 2 * X ≤ X * X := Nat.mul_le_mul_right _ aux_sym_5471
  have hP : AuxNs7 (aux_sym_3475 p) s s := by
    rw [p.as_sum_range, map_sum]
    refine (aux_sym_4958.aux_sym_39 _ (D := s) (B := 2 ^ (X * X + X)) fun k hk => ?_).mono le_rfl ?_
    · have aux_sym_5336 := Finset.mem_range.1 hk
      have c : AuxNs7 (rename some (p.coeff k)) (X * X) (X * X + X) := fun t ρ r1 r2 => by
        rw [aeval_rename]
        refine (pc X _ (one_le_pow₀ (by norm_num)) hu k).mono (Nat.mul_le_mul_right _ (by omega)) ?_ _ ρ r1
          fun i => r2 _
        rw [← pow_succ', ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ hd).trans (le_of_eq (by ring)))
      rw [aux_eq_lem_5525]
      exact (c.mul (AuxNs7.pow none k)).mono (by omega) le_rfl
    · have : ((Finset.range (p.natDegree + 1)).card : ℝ) ≤ 2 ^ X := by
        rw [Finset.card_range]
        exact_mod_cast (by omega : p.natDegree + 1 ≤ X + 1).trans Nat.lt_two_pow_self
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  let x : Option σ → L := fun o => o.elim u T
  have e0 : aeval x (aux_sym_3475 p) = 0 := by rw [aux_lem_9379, pm, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have e1 : aeval x (pderiv none (aux_sym_3475 p)) = aux_sym_3635 T u := by
    rw [mvpoly_poly_eq_lem_95, aux_lem_9379, ← Polynomial.derivative_map, pm, Polynomial.derivative_map, Polynomial.eval_map,
      ← Polynomial.aeval_def, aux_sym_3635]
  have key : ∃ g, AuxNs7 g ((Λ.card + 1) * (3 * s)) ((Λ.card + 1) * (17 * (s * s))) ∧
      aux_sym_3635 T u ^ (2 * Λ.card) * aux_sym_687 δ Λ (aeval x q) = aeval x g := by
    have aux_sym_9323 : s ≤ s * s := Nat.le_mul_self s
    induction Λ using Finset.induction_on with
    | empty => exact ⟨q, AuxNs7.mono hq (by simp; omega) (by simp; omega), by simp [aux_sym_687]⟩
    | insert a Λ ha ih =>
      rw [Finset.card_insert_of_notMem ha] at hΛ ⊢
      obtain ⟨g, g1, g2⟩ := ih (by omega) fun p h => hp p (Finset.mem_insert_of_mem h)
      obtain ⟨a1, a2⟩ := hp a (Finset.mem_insert_self _ _)
      have b : (Λ.card + 1) * (3 * s) ≤ 3 * (s * s) :=
        (Nat.mul_le_mul_right _ (by omega : Λ.card + 1 ≤ s)).trans (le_of_eq (by ring))
      refine ⟨_, (AuxNs7.aux_sym_212 H none (some i₀) hP (m := 2 * Λ.card) (e := a.1) (k := a.2) (by omega) (by omega) (by omega)
        (by omega) g1).mono (le_of_eq (by ring)) (by rw [add_mul (Λ.card + 1) 1, one_mul]; omega), ?_⟩
      rw [← aux_sym_302 δ x (a := none) (b := some i₀) (y := aux_sym_687 δ Λ (aeval x q)) (by simp) h1 (fun i n1 aux_sym_6544 => by
        obtain _ | i := i
        · exact (n1 rfl).elim
        · exact h0 i fun c => aux_sym_6544 (congrArg some c)) e0 _ _ _ (by rw [e1]; exact g2), e1]
      congr 1
      rw [aux_sym_687, Finset.prod_insert ha, map_mul, Module.End.mul_apply]
      simp [aux_sym_687]
  obtain ⟨g, g1, g2⟩ := key
  rw [g2]
  have c1 : Λ.card + 1 ≤ s := by omega
  have t : X ^ 18 = X ^ 6 * (s * (s * s)) := by rw [hs]; ring
  have aux_sym_7625 : 64 * (s * (s * s)) ≤ X ^ 18 := t ▸ Nat.mul_le_mul_right _ (Nat.pow_le_pow_left aux_sym_5471 6)
  have aux_sym_8407 : X * ((Λ.card + 1) * (3 * s)) ≤ 3 * (s * (s * s)) :=
    (Nat.mul_le_mul (by omega : X ≤ s) (Nat.mul_le_mul_right _ c1)).trans (le_of_eq (by ring))
  have aux_sym_6691 : (Λ.card + 1) * (17 * (s * s)) ≤ 17 * (s * (s * s)) :=
    (Nat.mul_le_mul_right _ c1).trans (le_of_eq (by ring))
  refine (aux_sym_4240.comp (T := T) (x := x) (E := X) (W := 2 ^ X) g1 (one_le_pow₀ (by norm_num)) fun o => ?_).mono (by omega) ?_
  · obtain _ | i := o
    · exact hu
    · exact (aux_sym_4240.aux_sym_353 i).mono (by omega) (one_le_pow₀ (by norm_num))
  · rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
end aux_sym_9078.aux_sym_6397
end

section
namespace aux_sym_9078.aux_sym_3096
open Polynomial
theorem aux_lem_6086 (p1 : aux_sym_918) (aux_sym_838 : aux_sym_7320) (sg : cardSumDef) (refl : mvpolyAevalProdDef_4) (ext : auxDef_10730) (h4 : aux_sym_9345) (aux_sym_10106 : aux_sym_515) (prim : intermediateFieldFinrankSumDef)
    (aux_sym_8326 : auxDef_11107) (aux_sym_1107 : derivationDef_32) (aux_sym_5143 : derivationMvpolyFinsetDef_2) : intermediateFieldMvpolyFinrankDef_3 := by
  intro n R₀ hR hn₀
  obtain ⟨c₀, b₀, aux_sym_5143⟩ := aux_sym_5143 R₀ hR
  let aux_sym_6232 : ℕ → ℕ := fun W => (n + 4) * W ^ 3
  let f1 : ℕ → ℕ := fun W => (aux_sym_6232 W + 1) * aux_sym_6232 W * (2 * aux_sym_6232 W) + aux_sym_6232 W ^ c₀
  let f2 : ℕ → ℕ := fun W => aux_sym_6232 W + (aux_sym_6232 W + (f1 W + 1) * aux_sym_6232 W)
  let h_step_53285 : ℕ → ℕ := fun W => W ^ (n + 1) * W
  let aux_sym_2616 : ℕ → ℕ := fun W => h_step_53285 W + ((h_step_53285 W + f2 W) * h_step_53285 W + aux_sym_6232 W * aux_sym_6232 W) + (aux_sym_6232 W + 1) * aux_sym_6232 W
  have aux_sym_768 : aux_sym_3620.aux_sym_1315 _ aux_sym_6232 := (aux_sym_3620.aux_sym_1315.const _).mul (aux_sym_3620.aux_sym_1315.aux_decl_6.pow 3)
  have aux_sym_8407 : aux_sym_3620.aux_sym_1315 _ f1 := (((aux_sym_768.add (aux_sym_3620.aux_sym_1315.const 1)).mul aux_sym_768).mul ((aux_sym_3620.aux_sym_1315.const 2).mul aux_sym_768)).add (aux_sym_768.pow c₀)
  have aux_sym_6691 : aux_sym_3620.aux_sym_1315 _ f2 := aux_sym_768.add (aux_sym_768.add ((aux_sym_8407.add (aux_sym_3620.aux_sym_1315.const 1)).mul aux_sym_768))
  have aux_sym_5482 : aux_sym_3620.aux_sym_1315 _ h_step_53285 := (aux_sym_3620.aux_sym_1315.aux_decl_6.pow _).mul aux_sym_3620.aux_sym_1315.aux_decl_6
  have aux_sym_5404 : aux_sym_3620.aux_sym_1315 _ aux_sym_2616 := (aux_sym_5482.add (((aux_sym_5482.add aux_sym_6691).mul aux_sym_5482).add (aux_sym_768.mul aux_sym_768))).add ((aux_sym_768.add (aux_sym_3620.aux_sym_1315.const 1)).mul aux_sym_768)
  obtain ⟨c, e₁, hc⟩ := aux_sym_5404.ex
  refine ⟨c, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 hn₀)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 0) b₀)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 0) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), ?_⟩
  clear e₁ aux_sym_5404
  intro L _ _ _ T hT κ _ x X₂ C D₀ M N J O aux_sym_2706 B h_step_48209 hN hκ hx aux_sym_5952 hC hS hO hB aux_sym_4293
  classical
  have := hT.isAlgebraic_field
  obtain ⟨e, he, hu⟩ := prim (AuxNs187 T) L κ x
  rw [← h_step_48209] at he hu
  set u := ∑ i, (e i : L) * x i with h_step_12282
  have hi : IsIntegral (AuxNs187 T) u := Algebra.IsIntegral.isIntegral u
  have : FiniteDimensional (AuxNs187 T) aux_sym_2706 := hu ▸ IntermediateField.adjoin.finiteDimensional hi
  have hN' : aux_sym_377 T u = N := by rw [← hN, ← hu, IntermediateField.adjoin.finrank hi]; rfl
  have aux_sym_2527 : u ∈ aux_sym_2706 := hu ▸ IntermediateField.mem_adjoin_simple_self _ u
  have h_step_41757 : ∀ i, T i ∈ aux_sym_2706 := fun i => aux_sym_2706.algebraMap_mem ⟨T i, aux_sym_2301 T i⟩
  set W := X₂ + N + D₀ + M + 2 with hW
  have hc := hc W (by omega)
  obtain ⟨X, hX⟩ : ∃ X, X = aux_sym_6232 W := ⟨_, rfl⟩
  have aux_sym_3055 : (n + 4) * W ≤ X := hX ▸ Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) W)
  have aux_sym_9490 : ∀ a b d, a ≤ W → b ≤ W → d ≤ W → a * (b * d) ≤ X := fun a b d ha hb hd => by
    calc _ ≤ W * (W * W) := Nat.mul_le_mul ha (Nat.mul_le_mul hb hd)
      _ = 1 * W ^ 3 := by ring
      _ ≤ X := hX ▸ Nat.mul_le_mul_right _ (by omega)
  have aux_sym_4648 : 4 * W ≤ X := (Nat.mul_le_mul_right W (by omega)).trans aux_sym_3055
  have h_step_39768 : (n + 1) * D₀ + 2 * N ≤ X := by
    have := Nat.mul_le_mul_left (n + 1) (show D₀ ≤ W by omega)
    have e : (n + 4) * W = (n + 1) * W + 3 * W := by ring
    omega
  have aux_sym_6212 : ∀ Y : ℕ, (1 : ℝ) ≤ 2 ^ Y := fun Y => one_le_pow₀ one_le_two
  have aux_sym_6786 : aux_sym_4240 T u X₂ (2 ^ X) := (aux_sym_4240.aux_sym_39 Finset.univ fun i _ => (((aux_sym_4240.natCast (e i)).mono le_rfl (B' := (N : ℝ) ^ 2)
    (by exact_mod_cast hN ▸ he i)).mul (hx i))).mono (by omega)
    ((aux_sym_5701.mul (a := X₂) ⟨by positivity, by exact_mod_cast hκ⟩ (((aux_sym_5701.aux_sym_121 le_rfl).pow le_rfl).mul (aux_sym_5701.aux_sym_5862 X₂))).le (by omega))
  obtain ⟨sd, Δ, h_step_1397, -, ⟨b, aux_sym_6682, hb⟩, -⟩ := aux_sym_8326 _ L T hT u X₂ _ (aux_sym_6212 X) aux_sym_6786
  rw [hN'] at sd aux_sym_6682
  obtain ⟨a, Δ', rfl, h_step_49070⟩ := (aux_sym_838 _ Δ 0 0 0).2.2 h_step_1397
  obtain ⟨δ, hδ⟩ := aux_sym_1107 _ L T hT (Pi.single 0 (T 0))
  have d0 : δ (T 0) = T 0 := by rw [hδ, Pi.single_eq_same]
  have d1 : ∀ i, i ≠ 0 → δ (T i) = 0 := fun i hi => by rw [hδ, Pi.single_eq_of_ne hi]
  choose g hg using alg_hom_eq_of_intermediate_field_lem_6 aux_sym_2706
  have aux_sym_519 : B.card ≤ N := (Finset.card_le_univ B).trans_eq ((AlgHom.card (AuxNs187 T) aux_sym_2706 L).trans hN)
  let μ := (Fin (n + 1) → Fin D₀) × Fin (aux_sym_377 T u)
  let mon : μ → L := fun m => (∏ i, T i ^ (m.1 i : ℕ)) * u ^ (m.2 : ℕ)
  have aux_sym_2718 : ∀ m, mon m ∈ aux_sym_2706 := fun m => mul_mem (prod_mem fun i _ => pow_mem (h_step_41757 i) _) (pow_mem aux_sym_2527 _)
  have sp : ∀ k ≤ N, aux_sym_4240 T (u ^ k) (N * X₂) (2 ^ (X * X)) := fun k hk =>
    (aux_sym_6786.pow k).mono (Nat.mul_le_mul_right _ hk) ((aux_sym_5701.aux_sym_5862 X).pow (by omega)).2
  have aux_sym_10448 : ∀ m, aux_sym_4240 T (mon m) ((n + 1) * D₀ + N * X₂) (2 ^ (X * X)) := fun m => by
    simpa using (aux_sym_4240.aux_decl_100 Finset.univ fun i _ => ((aux_sym_4240.aux_sym_353 (T := T) i).pow (m.1 i)).mono (D' := D₀) (B' := 1)
      (by simp) (by simp)).mul (sp m.2 (hN' ▸ m.2.2.le))
  have main := fun (m : μ) (t : Fin M × Fin B.card) => aux_sym_6083 δ ext refl h4 aux_sym_10106 hT d0 d1 hN aux_sym_5952 hC hS hO hB g hg
    (Δ' ^ (2 * (aux_sym_2064 N t.1).card)) (mul_mem (aux_sym_2718 m) (pow_mem aux_sym_2527 t.2)) (D := (n + 1) * D₀ + 2 * N * X₂)
    (D₁ := 2 * (aux_sym_2064 N t.1).card * (N ^ 2 * X₂) + X ^ c₀) (e := a * (2 * (aux_sym_2064 N t.1).card)) (k := t.1)
    (one_le_mul_of_one_le_of_one_le (aux_sym_6212 _) (aux_sym_6212 _)) (aux_sym_6212 (f1 W))
    (((aux_sym_10448 m).mul (sp t.2 (t.2.2.le.trans aux_sym_519))).mono (le_of_eq (by ring)) le_rfl) (by
      have cl : (aux_sym_2064 N t.1).card ≤ X := (card_lem_168 N t.1).trans (aux_sym_9490 _ _ _ (by omega) (by omega) (by omega))
      have hq : aux_sym_4958 ((∏ i, MvPolynomial.X (some i) ^ (m.1 i : ℕ)) * MvPolynomial.X none ^ (m.2 + t.2 : ℕ)) X (2 ^ X) :=
        fun s ρ r1 r2 => by
          simp only [map_mul, map_prod, map_pow, MvPolynomial.aeval_X, norm_mul, norm_prod, norm_pow]
          have aux_sym_5336 : ∏ i, ‖s (some i)‖ ^ (m.1 i : ℕ) ≤ ρ ^ ((n + 1) * D₀) :=
            calc _ ≤ ∏ _i : Fin (n + 1), ρ ^ D₀ := by
                  gcongr ∏ _, ?_ with i
                  exact (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans (pow_le_pow_right₀ r1 (m.1 i).2.le)
              _ = _ := by simp [← pow_mul, mul_comm]
          have aux_sym_5555 : ‖s none‖ ^ (m.2 + t.2 : ℕ) ≤ ρ ^ (2 * N) := (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans
            (pow_le_pow_right₀ r1 (by have := m.2.2; have := t.2.2; omega))
          refine aux_lem_804 (B := 1) (by positivity) ?_ r1 h_step_39768 (aux_sym_6212 X)
          rw [one_mul, pow_add ρ]; exact mul_le_mul aux_sym_5336 aux_sym_5555 (by positivity) (by positivity)
      have s1 := aux_sym_5143 _ L T hT δ 0 d0 d1 u X _ (aux_sym_2064 N t.1) (by omega) (aux_sym_6786.mono (by omega) le_rfl) (by omega) hq cl
        fun p hp => by
          obtain ⟨-, aux_sym_1323, aux_sym_1492⟩ := (aux_lem_29019 (e := p.1) (m := p.2)).1 hp
          have := aux_sym_9490 1 p.1 t.1 (by omega) (by omega) (by omega)
          omega
      have s2 := ((aux_sym_6682.pow (2 * (aux_sym_2064 N t.1).card)).mul s1).mono le_rfl (B' := 2 ^ f1 W)
        (((((aux_sym_5701.aux_sym_105 X).pow (m := X) (by have := aux_sym_9490 1 N N (by omega) (by omega) (by omega); rw [sq]; omega)).pow
          (m := 2 * X) (by omega)).mul (aux_sym_5701.aux_sym_5862 _)).le (le_of_eq (by rw [hX])))
      rw [← mul_assoc, ← mul_pow, mul_comm b, hb] at s2
      simpa [mon, pow_add, mul_pow, pow_mul, mul_assoc] using s2)
  choose cc G F l aux_sym_4939 aux_sym_7803 aux_sym_2568 aux_sym_4641 using main
  have hκ' := aux_lem_1971 (aux_lem_30834 hT.1)
  have aux_sym_1713 : Fintype.card μ = N * D₀ ^ (n + 1) := by simp [μ, hN', mul_comm]
  have h_step_19782 : Fintype.card μ ≤ h_step_53285 W := by
    rw [aux_sym_1713, mul_comm]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
  obtain ⟨z, z0, hz, aux_sym_10669⟩ := aux_sym_378 sg (aux_lem_30834 hT.1) cc G F _ _ (fun t => pow_ne_zero _ (hκ'.aux_sym_82 (ne_zero_of_mvpoly_lem_22 aux_sym_5952)))
    (fun t => hκ'.aux_sym_82 (by rw [map_pow]; exact pow_ne_zero _ (ne_zero_of_mvpoly_lem_22 h_step_49070))) aux_sym_7803 aux_sym_4641
    (D := (n + 1) * D₀ + 2 * N * X₂ + (C + 1) * M) (B := 2 ^ f2 W)
    (fun m t i => (aux_sym_4939 m t i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ t.1.2.le) _)) Nat.one_le_two_pow
    (fun m t s => by
      have := ((p1 _ _ _ _ (aux_sym_2568 m t)).2 s).trans (((aux_sym_5701.aux_sym_121 (Y := X) (by omega)).mul ((aux_sym_5701.aux_sym_121 (Y := X) (by omega)).mul
        ((aux_sym_5701.aux_sym_105 _).pow (m := X) (by omega)))).le (b := f2 W) (le_of_eq (by rw [hX])))
      exact_mod_cast this) (by rw [aux_sym_1713]; simpa using aux_sym_4293)
  set Ψ := ∑ m, (z m : L) * mon m with hΨ
  have h_step_10832 : Ψ ∈ aux_sym_2706 := sum_mem fun m _ => mul_mem (intCast_mem _ _) (aux_sym_2718 m)
  have aux_sym_7216 : aux_sym_3635 T u ∈ aux_sym_2706 := by
    rw [aux_sym_3635, aeval_sum_eq_lem]; exact sum_mem fun i _ => mul_mem (aux_sym_2706.algebraMap_mem _) (pow_mem aux_sym_2527 i)
  have h_step_18000 : Ψ ≠ 0 := fun e => z0 (aux_lem_11527 hT.1 u D₀ z e)
  have h_step_35557 := aux_sym_4240.aux_sym_39 Finset.univ fun m _ => ((aux_sym_4240.aux_lem_279 (T := T) (z m)).mono le_rfl
    (B' := (Fintype.card μ * 2 ^ f2 W) ^ Fintype.card μ) (by exact_mod_cast aux_sym_10669 m)).mul (aux_sym_10448 m)
  refine ⟨⟨Ψ * aux_sym_3635 T u, mul_mem h_step_10832 aux_sym_7216⟩, fun e => mul_ne_zero h_step_18000 (aux_ne_zero_lem_575 u) (congrArg Subtype.val e),
    (h_step_35557.mul sd).mono (le_of_eq (by ring)) ((((aux_sym_5701.aux_sym_121 h_step_19782).mul ((((aux_sym_5701.aux_sym_121 h_step_19782).mul (aux_sym_5701.aux_sym_5862 _)).pow h_step_19782).mul (aux_sym_5701.aux_sym_5862 _))).mul
      ((aux_sym_5701.aux_sym_105 X).pow (m := X) (by omega))).le (le_trans (le_of_eq (by rw [hX])) hc)), fun ι hι => ?_⟩
  have d := of_mvpoly_lem_37 hT.1 hO
  obtain ⟨hK, hL, hL'⟩ := hO.aux_decl_142 δ hT.1 d0 d1
  have aux_sym_4387 : ∀ (g : L ≃ₐ[AuxNs187 T] L), ∀ a ∈ aux_decl_700 T, O.valuation (g a) ≤ 1 := fun g a ha =>
    (O.valuation_le_one_iff _).2 (hO.aux_decl_700 (mem_of_ring_hom_lem_37 (g : L →+* L) (eq_of_alg_hom_lem_170 g) ha))
  have aux_sym_7754 := prod_le_of_valuation_finset_lem (v := O.valuation) B (fun σ => g σ Ψ) (fun σ => g σ u) (fun σ => aux_sym_4387 _ _ aux_sym_6786.1)
    (γ := O.valuation (T 0) ^ M) (fun i hi => by
      have m1 : Ψ * u ^ i ∈ aux_decl_700 T := mul_mem h_step_35557.1 (pow_mem aux_sym_6786.1 i)
      obtain ⟨b, hb⟩ := d.aux_sym_138 hB M ⟨_, mul_mem h_step_10832 (pow_mem aux_sym_2527 i)⟩ fun σ => hO.aux_decl_700 (mem_of_intermediate_field_alg_hom_lem_2 σ m1)
      simp only [← hg] at hb
      simp only [← map_pow (g _), ← map_mul (g _)]
      refine d.aux_sym_597 δ d0 hL hL' N M (O.valuation.map_sum_le fun σ _ => aux_sym_4387 _ _ m1) hb fun k hk => ?_
      have e1 : aux_sym_687 δ (aux_sym_2064 N k) (Ψ * u ^ i) = ∑ m, (z m : L) * aux_sym_687 δ (aux_sym_2064 N k) (mon m * u ^ i) := by
        rw [hΨ, Finset.sum_mul, map_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [mul_assoc, eq_of_finset_lem_280 δ (δ.map_intCast _)]
      have e2 : aux_sym_687 δ (aux_sym_2064 N k) (∑ σ ∈ B, g σ (Ψ * u ^ i)) / T 0 ^ k = ∑ m, (z m : L) *
          (∑ σ ∈ B, g σ (aux_sym_687 δ (aux_sym_2064 N k) (mon m * u ^ i)) / T 0 ^ k - cc m (⟨k, hk⟩, ⟨i, hi⟩)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, hz, sub_zero, Finset.mul_sum]
        rw [Finset.sum_comm, map_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [eq_of_alg_hom_finset_lem_5 δ _ (eq_of_alg_hom_lem_238 δ hK _), e1, map_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun m _ => by rw [map_mul, map_intCast, mul_div_assoc]
      refine (div_lt_one₀ (pow_pos d.aux_sym_233 k)).1 ?_
      change _ / O.valuation (T 0) ^ k < 1
      rw [← map_pow, ← map_div₀, e2]
      refine O.valuation.map_sum_lt one_ne_zero fun m _ => ?_
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (le_of_valuation_lem_254 _ _)) (l m (⟨k, hk⟩, ⟨i, hi⟩))) hι
  have inj : Function.Injective fun σ => g σ u := fun σ σ' e =>
    IntermediateField.algHom_ext_of_eq_adjoin _ hu.symm fun y hy => by
      obtain rfl : y = u := hy
      rw [← hg, ← hg]; exact e
  obtain ⟨s, aux_sym_4847, hs⟩ := alg_hom_multiset_iff_lem (K := AuxNs187 T) (g ι u)
  obtain ⟨s', rfl⟩ := Multiset.le_iff_exists_add.1 ((Multiset.le_iff_subset (((B.erase ι).nodup).map inj)).2
    (show (B.erase ι).val.map (fun σ => g σ u) ⊆ s from fun y hy => by
      obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.1 hy
      exact (hs _).2 ⟨fun e => Finset.ne_of_mem_erase hσ (inj e), g σ * (g ι)⁻¹, by simp⟩))
  rw [minpoly.algEquiv_eq, aeval_algHom_apply, Multiset.map_add, Multiset.prod_add, Multiset.map_map] at aux_sym_4847
  rw [← hg]
  change O.valuation (g ι (Ψ * aeval u _)) ≤ _
  rw [map_mul (g ι), aux_sym_4847, ← mul_assoc, map_mul]
  refine (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (multiset_prod_mem _ fun y hy => ?_))).trans aux_sym_7754
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨-, g', rfl⟩ := (hs r).1 (Multiset.mem_add.2 (.inr hr))
  exact sub_mem ((O.valuation_le_one_iff _).1 (aux_sym_4387 _ _ aux_sym_6786.1)) ((O.valuation_le_one_iff _).1 (aux_sym_4387 (g' * g ι) _ aux_sym_6786.1))
end aux_sym_9078.aux_sym_3096
end

section
namespace aux_sym_9078.aux_sym_6091.aux_sym_5345
open NumberField
theorem aux_lem_32721 : auxDef_11241 := by
  intro R₀ hR
  refine ⟨7, le_trans (by norm_num) hR, fun Y aux_sym_2733 aux_sym_10151 aux_sym_3759 hN => by_contra fun h => ?_⟩
  push Not at h
  have n0 : Y ^ 7 ≠ 0 := by positivity
  have c1 : aux_sym_2733.primeFactors.card ≤ Y := by
    refine (Nat.pow_le_pow_iff_right one_lt_two).1 (le_trans ?_
      ((Nat.le_of_dvd aux_sym_3759 (Nat.prod_primeFactors_dvd aux_sym_2733)).trans hN))
    exact Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have c2 : (Nat.primesLE (Y ^ 7)).card ≤ 2 * Y + 1 := by
    have sub : Nat.primesLE (Y ^ 7) ⊆ Finset.range (Y + 1) ∪ aux_sym_2733.primeFactors := fun p hp => by
      obtain ⟨a, b⟩ := Nat.mem_primesLE.1 hp
      rcases le_or_gt p Y with c | c
      · exact Finset.mem_union_left _ (Finset.mem_range.2 (by omega))
      · exact Finset.mem_union_right _ (b.mem_primeFactors (h p b c a) aux_sym_3759.ne')
    have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at this
    omega
  have aux_sym_10146 : Y ^ 7 + 1 ≤ 2 ^ (Y * 7) := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
  have aux_sym_10046 : Nat.lcmUpto (Y ^ 7) ≤ (2 ^ (Y * 7)) ^ (2 * Y + 1) := by
    rw [Nat.lcmUpto_eq_prod_pow_log]
    exact (Finset.prod_le_pow_card _ _ _ fun p _ => (Nat.pow_log_le_self p n0).trans ((Nat.le_succ _).trans aux_sym_10146)).trans
      (Nat.pow_le_pow_right (by positivity) c2)
  have aux_sym_4544 := (Chebyshev.two_pow_le_mul_lcmUpto (Y ^ 7)).trans (Nat.mul_le_mul aux_sym_10146 aux_sym_10046)
  rw [← pow_succ', ← pow_mul, Nat.pow_le_pow_iff_right one_lt_two] at aux_sym_4544
  have aux_sym_6327 : 2 ^ 5 * Y ^ 2 ≤ Y ^ 7 := by
    rw [show Y ^ 7 = Y ^ 5 * Y ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left aux_sym_10151 5)
  nlinarith
end aux_sym_9078.aux_sym_6091.aux_sym_5345
end

section
namespace aux_sym_9078.aux_sym_6091.I
open MvPolynomial
open aux_sym_9078.aux_sym_3096
theorem aux_lem_18923 (p1 : aux_sym_3096.aux_sym_918) (st : aux_sym_3096.auxDef_13006) : auxDef_10561 := fun m R₀ hR _ => ⟨5, aux_sym_3620.aux_sym_8093 1 (le_trans (by norm_num) hR),
    fun σ _ L _ _ _ S X Y Z T ξ ev N h y2 hX aux_sym_5944 f hf e => by
  have a1 := aux_mem_lem_80 h
  have v : ∀ φ : aux_sym_4464 T →+* ℂ, val φ (N ^ Y * aeval ξ f) = N ^ Y * aeval (fun i => val φ (ξ i)) f := fun φ => by
    rw [aux_lem_585 φ (pow_mem (natCast_mem _ N) _) (aux_sym_8037 _ a1 f), aux_lem_531 φ (natCast_mem _ N),
      aux_sym_10227 φ a1]
    simp
  have aux_sym_5336 := Nat.mul_le_mul_right Y hX
  have aux_sym_5555 : X * (X * Y + (Y + X * Y) + 1) ≤ Z := (Nat.mul_le_mul hX (show _ ≤ Y ^ 4 by
    have := Nat.mul_le_mul_right (Y * Y) (Nat.mul_le_mul y2 y2)
    nlinarith)).trans (pow_succ' Y 4 ▸ aux_sym_5944)
  refine (mul_eq_zero.1 (st σ L T h.basis ℂ ev (N ^ Y * aeval ξ f) (X * Y) (X * Y + (Y + X * Y)) X Z h.indep
    ⟨?_, fun φ ρ h1 h2 => ?_⟩ (aux_sym_2988 h (mul_mem (pow_mem (natCast_mem _ N) _) (aux_sym_8037 _ (fun i =>
      IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)) f))) ((Nat.mul_le_mul_left X (by omega)).trans aux_sym_5555) aux_sym_5555
    (by rw [v, funext h.aux_sym_4299, e, mul_zero]))).resolve_left
      (pow_ne_zero _ (Nat.cast_ne_zero.2 h.pos.ne'))
  · rw [aeval_def, eval₂_eq, Finset.mul_sum]
    refine sum_mem fun μ hμ => ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((le_totalDegree hμ).trans (p1 _ f _ _ hf).1)
    rw [pow_add, mul_mul_mul_comm, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact mul_mem (mul_mem (pow_mem (natCast_mem _ N) _) (intCast_mem _ _))
      (prod_mem fun i _ => mul_pow (N : L) _ _ ▸ pow_mem (h.hs i).1 _)
  · have := hf _ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ h1))
      (norm_le_of_ring_hom_complex_lem_18 h φ h1 h2)
    rw [v, norm_mul, norm_pow, Complex.norm_natCast, pow_add, pow_add, pow_mul, pow_mul, mul_assoc,
      mul_assoc, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ N.cast_nonneg (by exact_mod_cast h.le) _) this (norm_nonneg _)
      (by positivity)⟩
theorem aux_lem_32968 (r : auxDef_10561) : complexDef_470 := fun g M m R₀ hR hg₀ _ hm₀ => by
  obtain ⟨c, b₁, H⟩ := r m R₀ hR hm₀
  refine ⟨(2 * g + 2) * c, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 1 hg₀)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 1) b₁)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 1) hR ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun σ _ L _ _ _ S X Z T ξ ev N I t h aux_sym_9368 aux_sym_5944 => ?_⟩
  obtain ⟨Y, aux_sym_2778, y2, h_step_28263⟩ : ∃ Y, 4 ^ g + 1 ≤ Y ∧ X + 1 ≤ Y ∧ Y ^ c ≤ Z := by
    have a1 : 4 ^ g ≤ X ^ (2 * g) := pow_mul X 2 g ▸ Nat.pow_le_pow_left (by nlinarith) g
    have a2 := Nat.one_le_pow g 4 (by norm_num)
    have a3 : X + 2 ≤ X ^ 2 := by nlinarith
    have := Nat.mul_le_mul a1 a3
    exact ⟨X ^ (2 * g + 2), by rw [pow_add]; nlinarith, by rw [pow_add]; nlinarith, pow_mul X _ c ▸ aux_sym_5944⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, aux_sym_4958 f D B → aux_sym_4958 f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) h_step_28263 _ (((p.mono d le_rfl).aux_sym_60 (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := aux_sym_4958.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := q.1
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (prod_mem_lem_28 T I.u)) aux_sym_4958.aux_sym_62 (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (prod_mem_lem_28 T I.u')) aux_sym_4958.aux_sym_62 (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).aux_sym_60 (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).aux_sym_60 (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, h1, h2, h3, h4, q⟩
    refine ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u c₁)) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (aux_sym_4958.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := aux_sym_4257 c
      have := aux_sym_4257 c₁
      simpa using K ((x (I.u c)).pow (a c₁)) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) aux_sym_4958.aux_sym_62 (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)
end aux_sym_9078.aux_sym_6091.I
end

section
namespace aux_sym_9078.aux_sym_6091.aux_sym_5369
open aux_sym_9078.aux_sym_3096 MvPolynomial Filter Topology
theorem aux_lem_31982 (aux_sym_838 : aux_sym_3096.aux_sym_7320) (h3 : aux_sym_3096.aux_sym_5587) (aux_sym_8326 : aux_sym_3096.auxDef_11107) : mvpolyPolyRingHomDef_14 := by
  intro n q R₀ hR _ hq₀
  refine ⟨q + 4, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 hq₀)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), ?_⟩
  intro L _ _ _ T hT κ _ b N e Y hq hY h
  classical
  have := hT.isAlgebraic_field
  have one : (1 : ℝ) ≤ 2 ^ Y := one_le_pow₀ one_le_two
  let s : κ → MvPolynomial (Fin (n + 1)) ℤ := fun k => (N k : MvPolynomial (Fin (n + 1)) ℤ) * X 0 ^ e k
  have aux_sym_6248 : ∀ {F : Type} [Field F] (t : Fin (n + 1) → F) k, aux_sym_1037 t (s k) = N k * t 0 ^ e k := fun t k => by simp [s]
  have s0 : ∀ k, s k ≠ 0 := fun k => mul_ne_zero (Nat.cast_ne_zero.2 (h k).1.ne') (pow_ne_zero _ (X_ne_zero _))
  have aux_sym_9204 : ∀ k, (N k * T 0 ^ e k : L) ∈ AuxNs187 T := fun k => mul_mem (natCast_mem _ _) (pow_mem (aux_sym_2301 T 0) _)
  set u : κ → L := fun k => N k * T 0 ^ e k * b k with hu
  have du : ∀ k, aux_sym_3096.aux_sym_377 T (u k) ≤ Y := fun k => by
    refine le_trans ?_ (h k).2.2
    unfold aux_sym_3096.aux_sym_377
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := AuxNs187 T) (b k))
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _),
      ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.2
      (mul_mem ((IntermediateField.adjoin (AuxNs187 T) {b k}).algebraMap_mem ⟨_, aux_sym_9204 k⟩)
         (IntermediateField.mem_adjoin_simple_self _ _)))
  choose p pm pd aux_sym_9551 _ using fun k => h3 _ L T hT (u k) (h k).2.1.1
  choose Δ h_step_1397 h_step_34909 h_step_24506 h_step_40928 using fun k => (aux_sym_8326 _ L T hT (u k) Y _ one (h k).2.1).2
  obtain ⟨a₀, J, h_step_38518, aux_sym_5952⟩ := (aux_sym_838 _ (∏ k, Δ k) 0 0 0).2.2 (Finset.prod_ne_zero_iff.2 fun k _ => h_step_1397 k)
  have aux_sym_9461 : J ≠ 0 := fun h => aux_sym_5952 (h ▸ dvd_zero _)
  have h_step_12804 : ∀ k, Δ k ∣ X 0 ^ a₀ * J := fun k => h_step_38518 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  let a := a₀ + ∑ k, e k * (Y + 1)
  have aux_sym_10896 : ∀ k, e k * (Y + 1) + a₀ ≤ a := fun k => by
    have := Finset.single_le_sum (f := fun k => e k * (Y + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have sd : ∀ k, aux_sym_2492 n (s k) ∣ aux_sym_2492 n (X 0) ^ e k := fun k => by
    have : IsUnit (aux_sym_2492 n (N k)) := by
      rw [map_natCast, ← map_natCast (C : ℂ →+* _)]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (h k).1.ne')).map _
    simp only [s]
    rw [map_mul, map_pow, this.mul_left_dvd]
  have aux_sym_7269 : ∀ k i, i ≤ Y + 1 → aux_sym_2492 n (s k) ^ i * aux_sym_2492 n (Δ k) ∣ aux_sym_2492 n (X 0 * J) ^ (a + 1) := fun k i hi => by
    refine (mul_dvd_mul (pow_dvd_pow_of_dvd (sd k) i) (map_dvd _ (h_step_12804 k))).trans ?_
    rw [map_mul, map_mul, map_pow, ← pow_mul, ← mul_assoc, ← pow_add, mul_pow]
    refine mul_dvd_mul (pow_dvd_pow _ ?_) (dvd_pow_self _ (by omega))
    have := Nat.mul_le_mul_left (e k) hi
    have := aux_sym_10896 k
    omega
  have fs : ∀ k, aux_sym_2492 n (s k) ≠ 0 := fun k => (map_ne_zero_iff _ (aux_injective_lem_178 n)).2 (s0 k)
  have nd : ∀ k, (Polynomial.C (aux_sym_2492 n (s k)) * Polynomial.X).natDegree = 1 := fun k =>
    Polynomial.natDegree_C_mul_X _ (fs k)
  let aux_sym_8124 : MvPolynomial (Fin (n + 1)) ℤ →+* aux_sym_4464 T := (aux_sym_1037 T).codRestrict _ (aux_sym_8037 _ (aux_sym_1568 T))
  have ev : ∀ k (x : aux_sym_4464 T), ((((p k).map aux_sym_8124).eval x : aux_sym_4464 T) : L) = Polynomial.aeval (x : L) (minpoly (AuxNs187 T) (u k)) ∧
      (((Polynomial.derivative ((p k).map aux_sym_8124)).eval x : aux_sym_4464 T) : L) =
        Polynomial.aeval (x : L) (Polynomial.derivative (minpoly (AuxNs187 T) (u k))) := fun k x => by
    rw [← Polynomial.eval_map_algebraMap, ← Polynomial.eval_map_algebraMap, ← Polynomial.derivative_map, ← aux_sym_9551,
      Polynomial.derivative_map, Polynomial.derivative_map]
    simp only [Polynomial.eval_map]
    exact ⟨Polynomial.hom_eval₂ _ aux_sym_8124 (aux_sym_4464 T).subtype x, Polynomial.hom_eval₂ _ aux_sym_8124 (aux_sym_4464 T).subtype x⟩
  have aux_sym_638 : ∀ k, ((p k).map aux_sym_8124).eval ⟨u k, (h k).2.1.aux_sym_6480⟩ = 0 := fun k =>
    Subtype.ext ((ev k _).1.trans (minpoly.aeval _ _))
  refine ⟨J, a, ⟨fun k => ((p k).map (aux_sym_2492 n)).comp (Polynomial.C (aux_sym_2492 n (s k)) * Polynomial.X),
    aux_sym_2492 n (X 0 * J) ^ (a + 1), pow_ne_zero _ ((map_ne_zero_iff _ (aux_injective_lem_178 n)).2 (mul_ne_zero (X_ne_zero _) aux_sym_9461)),
    fun k => ?_, fun k => ?_⟩, aux_sym_5952, ?_, rfl, fun k => ?_, fun φ k y hy => ?_, fun g k hg => ?_⟩
  · rw [Polynomial.leadingCoeff_comp (by rw [nd]; exact one_ne_zero), ((pm k).map _).leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C_mul_X, (pm k).natDegree_map, pd]
    exact (Dvd.intro _ rfl).trans (aux_sym_7269 k _ ((du k).trans (Nat.le_succ _)))
  · obtain ⟨A, B, hAB⟩ := h_step_40928 k (p k) (aux_sym_9551 k)
    obtain ⟨c, hc⟩ := aux_sym_7269 k 1 (by omega)
    have := congrArg (fun r => (r.map (aux_sym_2492 n)).comp (Polynomial.C (aux_sym_2492 n (s k)) * Polynomial.X)) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp] at this
    refine ⟨Polynomial.C c * Polynomial.C (aux_sym_2492 n (s k)) * (A.map (aux_sym_2492 n)).comp (Polynomial.C (aux_sym_2492 n (s k)) * Polynomial.X),
      Polynomial.C c * (B.map (aux_sym_2492 n)).comp (Polynomial.C (aux_sym_2492 n (s k)) * Polynomial.X), ?_⟩
    rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul_X, Polynomial.derivative_map, hc, pow_one,
      Polynomial.C_mul, Polynomial.C_mul, ← this]
    ring
  · have aux_sym_8407 : ∀ k, aux_sym_4958 (Δ k) (Y ^ 4) (2 ^ Y ^ 4) := fun k => by
      have d2 : aux_sym_3096.aux_sym_377 T (u k) ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (du k) 2
      have y2 : Y + 1 ≤ Y ^ 2 := by nlinarith
      have := Nat.mul_le_mul y2 d2
      refine (h_step_34909 k).mono (by nlinarith) ?_
      rw [← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two (by nlinarith)
    have aux_sym_6691 : Fintype.card κ * Y ^ 4 ≤ Y ^ (q + 4) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (hq.trans (Nat.lt_pow_self (by omega)).le)
    refine (aux_sym_838 _ J _ _ 0).2.1 a₀ (h_step_38518 ▸ (prod_mem_lem_28 Finset.univ aux_sym_8407).mono aux_sym_6691 ?_)
    rw [← pow_mul, mul_comm]
    exact pow_le_pow_right₀ one_le_two aux_sym_6691
  · simp only []
    rw [Polynomial.natDegree_comp, nd, mul_one, (pm k).natDegree_map, pd]; exact du k
  · have e1 : φ.comp aux_sym_8124 = aux_sym_1037 fun i => val φ (T i) := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      rw [aeval_eq_of_mvpoly_lem_140, aeval_X, aux_lem_9595 φ (aux_sym_1568 T i)]; exact congrArg φ (Subtype.ext (aeval_X (R := ℤ) T i))
    have e2 := congrArg φ (aux_sym_638 k)
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, e1, ← aux_lem_9595 φ (h k).2.1.aux_sym_6480, ← hy, map_zero] at e2
    have aux_sym_7858 : eval (aux_sym_4323 fun i => val φ (T i)) (aux_sym_2492 n (s k)) = N k * val φ (T 0) ^ e k :=
      (RingHom.congr_fun (eval_eq_of_complex_lem_13 _) _).trans (aux_sym_6248 _ k)
    simp only [aux_sym_5475.aux_sym_7206, Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_map, eval_eq_of_complex_lem_13, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, aux_sym_7858]
    rwa [Polynomial.eval_map]
  · have aux_sym_1756 : g (u k) ∈ aux_sym_4464 T := mem_of_ring_hom_lem_7 (g : L →+* L) (eq_of_alg_hom_lem_170 g) (h k).2.1.aux_sym_6480
    have aux_sym_9835 : g (u k) - u k = (g (b k) - b k) * (N k * T 0 ^ e k) := by
      simp only [hu, map_mul, map_natCast, map_pow, eq_of_alg_hom_lem_170]; ring
    have aux_sym_6713 : g (u k) - u k ≠ 0 := by
      rw [aux_sym_9835, ← aux_sym_6248]; exact mul_ne_zero (sub_ne_zero.2 hg) ((aux_lem_1971 hT.1).aux_sym_82 (s0 k))
    obtain ⟨c, hc⟩ := ((p k).map aux_sym_8124).binomExpansion ⟨u k, (h k).2.1.aux_sym_6480⟩ (⟨_, aux_sym_1756⟩ - ⟨u k, (h k).2.1.aux_sym_6480⟩)
    rw [add_sub_cancel, aux_sym_638] at hc
    have hc' := congrArg Subtype.val hc
    push_cast at hc'
    rw [(ev k _).1, (ev k _).2, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero] at hc'
    have aux_sym_3724 : aux_sym_3096.aux_sym_3635 T (u k) = -(c * (g (u k) - u k)) :=
      mul_right_cancel₀ aux_sym_6713 (by unfold aux_sym_3096.aux_sym_3635; linear_combination -hc')
    obtain ⟨b', hb', aux_sym_8738⟩ := h_step_24506 k
    obtain ⟨r, hr⟩ := h_step_12804 k
    have aux_sym_755 := congrArg (aux_sym_1037 T) hr
    simp only [map_mul, map_pow, aeval_eq_of_mvpoly_lem_140, aeval_X] at aux_sym_755
    refine ⟨-(aux_sym_1037 T (s k * r * X 0 * J ^ a₀) * c * b'), neg_mem (mul_mem (mul_mem (aux_sym_8037 _ (aux_sym_1568 T) _) c.2) hb'.aux_sym_6480),
      a₀ + 1, ?_⟩
    rw [aux_sym_3724, aux_sym_9835] at aux_sym_8738
    simp only [map_mul, map_pow, aux_sym_6248]
    simp only [aeval_eq_of_mvpoly_lem_140, aeval_X]
    linear_combination (aeval T r * T 0 * aeval T J ^ a₀) * aux_sym_8738 - (T 0 * aeval T J ^ a₀) * aux_sym_755
end aux_sym_9078.aux_sym_6091.aux_sym_5369
end

section
namespace aux_sym_9078.aux_sym_6091.I
open Filter Topology Matrix MvPolynomial
open aux_sym_9078.aux_sym_5475 aux_sym_9078.aux_sym_3096
variable {g M : ℕ}
theorem aux_lem_9696 (aux_sym_1247 : AuxNs459) (a2 : aux_sym_9078.aux_sym_10) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (c0 : aux_sym_5475.AuxNs195) (aux_sym_741 : aux_sym_5475.auxDef_13623) (c2 : aux_sym_5475.auxDef_11752) (aux_sym_1112 : aux_sym_5475.AuxNs358) (p1 : aux_sym_3096.aux_sym_918)
    (aux_sym_6249 : aux_sym_3096.auxDef_10730) (d1 : algHomDef_243) (d2 : complexDef_123) (pr : auxDef_3002) (re : auxDef_10561) (aux_sym_2835 : mvpolyPolyRingHomDef_14) (op : auxDef_13882) : auxDef_538 :=
    fun g M m n lv R₀ hR h_step_39855 hm₀ hn₀ => by
  classical
  choose 𝓔 aux_sym_5432 aux_sym_10280 E2 using h_step_39855.2.2
  obtain ⟨-, ⟨𝒯, lv, hT⟩, -⟩ := lv
  obtain ⟨aux_sym_2847, b₁, R⟩ := re m R₀ hR hm₀
  obtain ⟨c, b₂, Eq⟩ := aux_sym_2835 n m R₀ hR hn₀ hm₀
  obtain ⟨k, e₁, hk⟩ : ∃ k, k = R₀ + 8 * M ^ 2 + 1 ∧ ∀ Y ≥ k, aux_sym_4958 (MvPolynomial.X (none : Option (aux_sym_6119 g M)) ^ (8 * M ^ 2) - 1) Y (2 ^ Y) ∧
      ∀ c₀, ∀ f ∈ 𝓔 c₀, aux_sym_4958 f Y (2 ^ Y) := ⟨_, rfl, fun Y hY => ⟨aux_sym_3620.mvpoly_lem_94 _ (by omega), fun c₀ f hf =>
        aux_sym_3620.aux_sym_2248 (aux_sym_5432 c₀ f hf) (by omega)⟩⟩
  refine ⟨n + 2 + (c + 1) + (m + (k + 1) * aux_sym_2847), (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 1 hn₀)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 1 hm₀)
    have aux_sym_6691 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 1 h_step_39855.1.le.1)
    have aux_sym_5404 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 1 (le_refl R₀))
    have aux_sym_9087 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 1) b₁)
    have aux_sym_7089 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 1) b₂)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 1) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible exact aux_sym_6691 _
      | with_reducible exact aux_sym_5404 _
      | with_reducible exact aux_sym_9087 _
      | with_reducible exact aux_sym_7089 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D aux_sym_5944 => ?_⟩
  have aux_sym_9368 := D.two
  have aux_sym_1403 : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + (k + 1) * aux_sym_2847) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := aux_mem_lem_80 D.mod
  have aux_sym_6446 : 0 < 8 * M ^ 2 := by have := lv.1; positivity
  have aux_sym_2072 : ∀ j, cond j τ' τ ∈ aux_sym_5808 g ∧ aux_sym_9136 M (cond j τ' τ) c₀ ≠ 0 ∧
      aux_sym_177 M c₀ (cond j τ' τ) = fun c => S (cond j I.u' I.u c) := fun j => j.rec
    ⟨D.loc.1, D.loc.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).1.symm⟩
    ⟨D.loc.2.1, D.loc.2.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).2.symm⟩
  have h_step_22281 := D.loc.2.2.2.2.1
  obtain ⟨aux_sym_2778, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self aux_sym_9368).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : aux_sym_6119 g M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (aux_sym_9368.trans xl) xl
    (pow_mul X _ aux_sym_2847 ▸ (aux_sym_1403 (by omega)).trans aux_sym_5944) _ (of_mvpoly_lem_49 (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065, aux_sym_3922⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le aux_sym_9368 fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      aux_sym_2988 D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have aux_sym_10735 : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have h_step_35026 := fun Y (h : X ^ (c + 1) ≤ Y) => ((aux_sym_4958.X 0).mul aux_sym_1492).mono (aux_sym_10735.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := aux_decl_33 aux_sym_6249 op D.mod (Q := Q) (fun φ i => aux_sym_4065 φ i _ (by
    simp [aux_lem_585 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) aux_sym_6446 (sub_eq_zero.1 (by
      simpa using R I.u _ aux_sym_2778 (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 lv.1.ne'
        simp only [map_sub, map_pow, rename_X, map_one, aeval_X, Option.elim, h_step_22281, ex, sub_eq_zero]
        rw [← Complex.exp_nat_mul]
        convert Complex.exp_two_pi_mul_I using 2
        push_cast
        field_simp)))
  obtain ⟨T₀, h_step_20771, h_step_41731⟩ := nz D.ty a1
  obtain ⟨U, u1, aux_sym_8753, aux_sym_10939⟩ := aux_sym_1112 g M 𝒯 lv c₀ T₀ ((hT _).2 h_step_20771)
  have n0 : ∀ p ∈ aux_sym_7939 T ξ, eval p.1 (mvpolyComplexDef_27 (mvpolyOptionDef J)) ≠ 0 → ∀ j, ∀ c ∈ T₀, p.2 (cond j I.u' I.u c) ≠ 0 := by
    rintro p ⟨φ, h1, h2⟩ h j c hc
    obtain ⟨G, -, e⟩ := D.div
    rw [h1, mvpoly_aeval_eq_of_complex_lem_8, map_mul, aeval_X, e, aux_lem_585 φ (a1 _) (aux_sym_8037 _ a1 G)] at h
    exact h2 _ ▸ h_step_41731 φ (left_ne_zero_of_mul (left_ne_zero_of_mul h)) j c hc
  have aux_sym_3836 := fun j => b.AuxNs334 c0 aux_sym_741 h_step_14905 U (Γ := aux_sym_2249 g M) (u1 ▸ inf_le_left) (by
    rw [aux_sym_8753, aux_sym_10939]; exact fun _ h _ h' => aux_eq_lem_14294 aux_sym_1247 a2 aux_sym_4350 lv h h') aux_sym_4257
    (fun s o => o.elim (∏ c ∈ T₀, s (cond j I.u' I.u c))⁻¹ fun c => s (cond j I.u' I.u c)) fun p hp h => by
      have aux_sym_5420 : ∀ i, AnalyticAt ℂ (fun s : Fin m → ℂ => s i) p.2 := analyticAt_pi_iff.1 analyticAt_id
      refine ⟨analyticAt_pi_iff.2 fun o => o.rec ((Finset.analyticAt_fun_prod _ fun c _ => aux_sym_5420 _).fun_inv
        (Finset.prod_ne_zero_iff.2 (n0 p hp.2 h j))) fun c => aux_sym_5420 _, ?_⟩
      obtain ⟨τ₁, h1, h2, h3⟩ := E2 c₀ (fun c => p.2 (cond j I.u' I.u c)) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 c₀ f hf) (by
          rw [aeval_rename, ← aux_sym_10280 c₀ _ (aux_sym_2072 j).1 (aux_sym_2072 j).2.1 f hf, (aux_sym_2072 j).2.2, ← h_step_22281]
          exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [aux_sym_10227 φ a1, ← funext h2, aux_sym_290, aeval_rename] at this
        rw [← this, ← h_step_22281, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) ⟨T₀, h_step_20771, n0 p hp.2 h j⟩
      rw [aux_sym_8753, aux_sym_10939]
      exact ⟨_, prod_eq_of_finset_card_lem aux_sym_4350 h_step_20771.1 h1 h2 h3 (n0 p hp.2 h j)⟩
  rw [aux_sym_8753, aux_sym_10939] at aux_sym_3836
  have p0 : (aux_sym_4323 fun i => val ev (T i), S) ∈ aux_sym_7939 T ξ := ⟨ev, rfl, fun i => (D.mod.aux_sym_4299 i).symm⟩
  have p1' : eval (aux_sym_4323 fun i => val ev (T i)) (mvpolyComplexDef_27 (mvpolyOptionDef J)) ≠ 0 := fun h => aux_sym_1323 (by
    rw [(mul_eq_zero.1 (D.mod.indep _ (h_step_35026 Z ((aux_sym_1403 (by omega)).trans aux_sym_5944)) ((mvpoly_aeval_eq_of_complex_lem_8 _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  obtain ⟨𝒮, Γ, ρ, h1, h2⟩ := aux_sym_229 aux_sym_1247 a2 aux_sym_4350 h_step_14905 c0 c2 d1 d2 pr lv aux_sym_1323 (size p1 (of_mvpoly_lem_49 (h_step_35026 _ le_rfl) _)
    (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self aux_sym_9368).le) (aux_sym_1403 (Nat.le_add_right _ _))))
    ((p1 _ J _ _ aux_sym_1492).1.trans (aux_sym_1403 (by omega))) aux_sym_4257 aux_sym_9620 (aux_sym_1403 (by rw [Fintype.card_fin]; omega)) aux_sym_3922 b
    (fun p hp => ⟨hp.1.trans h_step_22281, hp.2⟩) aux_sym_3836 (v₀ := fun j => aux_sym_1184 (cond j τ' τ)) (s₀ := S) fun j =>
      ⟨p1', ⟨rfl, p0⟩, prod_eq_of_finset_card_lem aux_sym_4350 h_step_20771.1 (aux_sym_2072 j).1 (aux_sym_2072 j).2.1 (aux_sym_2072 j).2.2 (n0 _ p0 p1' j)⟩
  have aux_sym_3338 := ((d2 g).2.2.2 fun j => aux_sym_1184 (cond j τ' τ)).1
  exact ⟨J, 𝒮, Γ, ρ, h1, _, h2, rfl, (congrArg sym (aux_sym_3338 false)).trans ((aux_sym_4350 g).1 τ D.loc.1),
    (congrArg sym (aux_sym_3338 true)).trans ((aux_sym_4350 g).1 τ' D.loc.2.1), rfl⟩
end aux_sym_9078.aux_sym_6091.I
end

section
namespace aux_sym_9078.aux_sym_6091.R
open Matrix Complex Filter Topology
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_1184 aux_sym_7103 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809 aux_sym_10930)
open aux_sym_9078.aux_sym_3096 (IC aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 aux_sym_4240 aux_sym_4958)
variable {g M m n : ℕ}
theorem aux_le_lem_5849 (m c : ℕ) (C : ℝ) : ∃ e : ℕ,
    e = (1 * m + 5 + 1 + 1 + 1) * c + (⌈C⌉₊ + (1 * m + 0 + 1 + 5 + 0 + 1)) ∧ ∀ (X Y d : ℕ) (Z : ℝ), 2 ≤ X → X ≤ Y → 0 ≤ Z → d ≤ X ^ m →
    (d + (X + 2 * (X * Z)) + 2) ^ c ≤ (Y + Z) ^ e ∧ C * ((d + 1) * (X + 2 * (X * Z)) + 1) ≤ (Y + Z) ^ e := by
  obtain ⟨k, e₁, hk⟩ : ∃ k : ℕ, k = ⌈C⌉₊ ∧ C ≤ k := ⟨_, rfl, Nat.le_ceil C⟩
  refine ⟨(1 * m + 5 + 1 + 1 + 1) * c + (k + (1 * m + 0 + 1 + 5 + 0 + 1)), by rw [e₁], fun X Y d Z h1 h2 h3 h4 => ?_⟩
  have a1 : (2 : ℝ) ≤ X := by exact_mod_cast h1
  have a2 : (X : ℝ) ≤ Y := by exact_mod_cast h2
  have hW : (2 : ℝ) ≤ Y + Z := by linarith
  have aux_sym_8407 : (X : ℝ) ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have aux_sym_6691 : Z ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have aux_sym_5404 : (2 : ℝ) ≤ (Y + Z) ^ 1 := by rwa [pow_one]
  have aux_sym_9087 : (d : ℝ) ≤ (Y + Z) ^ (1 * m) := le_trans (by exact_mod_cast h4) (AuxNs6879.aux_lem_31648 (by positivity) aux_sym_8407 m)
  have aux_sym_7089 : X + 2 * (X * Z) ≤ (Y + Z) ^ 5 := AuxNs6879.aux_lem_19528 hW aux_sym_8407 (AuxNs6879.aux_sym_611 hW (by positivity) aux_sym_5404 (AuxNs6879.aux_sym_611 hW h3 aux_sym_8407 aux_sym_6691))
  have aux_sym_4226 : (1 : ℝ) ≤ (Y + Z) ^ 0 := by simp
  exact ⟨AuxNs6879.aux_sym_4375 hW (AuxNs6879.aux_lem_31648 (by positivity) (AuxNs6879.aux_lem_19528 hW (AuxNs6879.aux_lem_19528 hW aux_sym_9087 aux_sym_7089) aux_sym_5404) c) (Nat.le_add_right _ _),
    AuxNs6879.aux_sym_4375 hW (AuxNs6879.aux_sym_611 hW (by positivity) (hk.trans (AuxNs6879.aux_le_lem_10351 hW k))
      (AuxNs6879.aux_lem_19528 hW (AuxNs6879.aux_sym_611 hW (by positivity) (AuxNs6879.aux_lem_19528 hW aux_sym_9087 aux_sym_4226) aux_sym_7089) aux_sym_4226)) (Nat.le_add_left _ _)⟩
theorem aux_lem_28142 (aux_sym_1247 : AuxNs459) (p1 : aux_sym_3096.aux_sym_918) (h3 : aux_sym_3096.aux_sym_5587) (aux_sym_10718 : aux_sym_7320.aux_sym_2249) (aux_sym_1654 : aux_sym_3620.finrankDef_29) : auxDef_10423 := by
  rintro g M m n - R₀ hR ⟨aux_sym_1573, aux_sym_6827, -⟩ hm₀ -
  have hM := aux_sym_1573.aux_sym_233
  have hC := aux_sym_1654 g M R₀ aux_sym_1573
  obtain ⟨e, e₁, he⟩ := aux_le_lem_5849 m R₀ (aux_sym_3620.E 4 R₀)
  refine ⟨e, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 4 hm₀)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 4 (le_refl R₀))
    have aux_sym_6691 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 4) (le_refl (aux_sym_3620.E 4 R₀)))
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 4) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible exact aux_sym_6691 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun L _ _ _ I c₀ S X Z T ξ ev N Y J 𝒮 Γ ρ aux_sym_5412 hX hY aux_sym_8690 W hW p hp ⟨q, a, q0, aux_sym_1323, ha⟩ => ?_⟩
  obtain ⟨⟨hτ, -, h0, -, hz, hr⟩, φ, f1, f2⟩ := aux_sym_8690.aux_sym_8060 p hp
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, eq_of_complex_lem_1012]
  have aux_sym_6589 : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [aux_sym_3096.aux_lem_585 φ (natCast_mem _ N) (aux_mem_lem_694 aux_sym_5412.pos (aux_sym_5412.hs i).1), aux_sym_3096.aux_eq_lem_4, f2]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, aux_sym_6438⟩ := h3 _ L T aux_sym_5412.basis _ (aux_sym_5412.hs i).1
      have aux_sym_6135 := aux_sym_8601 φ (aux_sym_5412.hs i).aux_sym_6480 (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, aux_sym_6589] at aux_sym_6135
      have := AuxNs6879.poly_complex_le_of_mvpoly_lem a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (aux_sym_6438 _ _ (one_le_pow₀ one_le_two) (aux_sym_5412.hs i) k)).1) _ aux_sym_6135
      exact ⟨this.1, this.2.trans (a2 ▸ aux_sym_2988 aux_sym_5412 i)⟩
  obtain ⟨k, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := AuxNs6879.finrank_lem_8 _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast aux_sym_5412.pos.ne')
  have aux_sym_9236 : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (aux_sym_3657 i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have aux_sym_7472 : aux_sym_7320.AuxStruct101 M k (aux_decl_162 p.2) := ⟨hτ, aux_sym_5336, hz ▸ aux_sym_9236 _, fun c₁ c => by
    have := div_mem (aux_sym_9236 (I.u c)) (aux_sym_9236 (I.u c₁))
    rwa [(hr c).1, (hr c₁).1, aux_sym_177, aux_sym_177, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : aux_sym_7320.AuxNs211 M k (aux_decl_162 p.2) (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / aux_sym_9136 M (aux_decl_162 p.2) c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← aux_sym_177, ← (hr c).1, mul_assoc]
    refine ⟨aux_sym_3657 _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have aux_sym_8367 : ∀ x ∈ aux_sym_4464 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [aux_sym_3096.aux_lem_9595 _ hx, aux_sym_3096.aux_lem_9595 _ hx]; rfl
    have aux_sym_8407 := (aux_sym_5412.hs (I.u c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [aux_sym_8367 _ (aux_sym_3096.aux_sym_1568 T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [aux_sym_8367 _ (aux_sym_5412.hs _).aux_sym_6480, aux_sym_6589] at aux_sym_8407
    have aux_sym_6691 : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (aux_sym_8407.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, aux_sym_6544⟩ := he X Y _ W hX hY hW (by simpa using aux_sym_5555)
  obtain ⟨N', ⟨𝔥, d1, d2⟩, d3⟩ := aux_sym_6827 _ k _ aux_sym_7472 ho
  obtain ⟨γ, hγ⟩ := aux_sym_1573.red.1 _ hτ
  obtain ⟨aux_sym_7635, aux_sym_4725⟩ := (aux_sym_10718 g γ _).2 M _ _ k aux_sym_1573.base hM aux_sym_7472
  refine ⟨⟨𝔥, N', d1, d2, d3.trans n1⟩, γ, fun i j => ?_⟩
  rw [aux_sym_10930, show sym (auxDef_2809 γ (auxDef_10143 false p.2.1)) = _ from aux_eq_lem_13595 (AuxNs6879.aux_eq_lem_1907 aux_sym_1247 γ hτ).1.1]
  exact ((hC _ k _ (aux_sym_1573.red.2.1 _ hγ) aux_sym_7635 (aux_sym_4725 _ ho) i j).trans aux_sym_6544).trans (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])
end aux_sym_9078.aux_sym_6091.R
end

section
namespace aux_sym_9078.aux_sym_6091.R
open Matrix Complex Filter Topology
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_1184 aux_sym_7103 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809 aux_sym_10930)
open aux_sym_9078.aux_sym_3096 (IC aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 aux_sym_4240 aux_sym_4958)
variable {g M m n : ℕ}
theorem aux_le_lem_10170 (g m : ℕ) : ∃ c : ℕ,
    c = (m + 1 + ((4 + 1) * (g + g) + (4 + 1) * (g + g) + 1) + 1) + (g + g + 1 + 1) ∧ ∀ X l : ℕ, 2 ≤ X → m + 1 + ((4 * l) ^ (g + g) + (4 * l) ^ (g + g)) ≤ (X + l) ^ c ∧
    g + g + X ≤ X ^ c := by
  refine ⟨(m + 1 + ((4 + 1) * (g + g) + (4 + 1) * (g + g) + 1) + 1) + (g + g + 1 + 1), rfl, fun X l hX => ⟨?_, ?_⟩⟩
  · have hW : (2 : ℝ) ≤ X + l := by exact_mod_cast hX.trans (Nat.le_add_right X l)
    have a := AuxNs6879.aux_lem_31648 (by positivity) (AuxNs6879.aux_sym_611 hW (Nat.cast_nonneg l) (AuxNs6879.aux_le_lem_10351 hW 4) (n := 1) (by simp)) (g + g)
    exact_mod_cast AuxNs6879.aux_sym_4375 hW (AuxNs6879.aux_lem_19528 hW (AuxNs6879.aux_le_lem_10351 hW (m + 1)) (AuxNs6879.aux_lem_19528 hW a a)) (Nat.le_add_right _ _)
  · have hW : (2 : ℝ) ≤ X := by exact_mod_cast hX
    exact_mod_cast AuxNs6879.aux_sym_4375 hW (AuxNs6879.aux_lem_19528 hW (AuxNs6879.aux_le_lem_10351 hW (g + g)) (pow_one _).ge) (Nat.le_add_left _ _)
theorem aux_lem_32541 (H : auxDef_11178) : intermediateFieldComplexCardDef_2 := by
  intro g M m n h_step_17156 hM R₀ hR hg₀ _ hm₀ _
  obtain ⟨c, e₁, hc⟩ := aux_le_lem_10170 g m
  refine ⟨c, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 hg₀)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 hm₀)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 0) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun L _ _ _ I c₀ S X Z T ξ ev N l G aux_sym_5412 hX ho ok => ?_⟩
  have hl := ho.pos
  have h4 : 4 ∣ M := Dvd.dvd.trans ⟨4, rfl⟩ h_step_17156
  obtain ⟨a1, a2, -, -, -, a3⟩ := ok.loc
  obtain ⟨s1, s2⟩ := eq_of_ring_hom_complex_lem_73 H hM hl G.j a1 ok.root (fun a => (ok.sys a).1) fun c => (a3 c).1
  obtain ⟨t1, t2⟩ := eq_of_ring_hom_complex_lem_73 H hM hl G.j a2 ok.root (fun a => (ok.sys a).2) fun c => (a3 c).2
  obtain ⟨z, p⟩ := aux_lem_21878 hM h4 hl (aux_sym_6397.aux_lem_15725 s1 N) fun b c hc => by rw [s2 b c hc]; exact aux_sym_5412.hs _
  obtain ⟨-, p'⟩ := aux_lem_21878 hM h4 hl (aux_sym_6397.aux_lem_15725 t1 N) fun b c hc => by rw [t2 b c hc]; exact aux_sym_5412.hs _
  obtain ⟨n1, aux_sym_6544⟩ := hc X l hX
  have aux_sym_1186 : (2 : ℝ) ^ g * 2 ^ g * 2 ^ X ≤ 2 ^ X ^ c := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two aux_sym_6544
  let x : (Fin m ⊕ Unit) ⊕ ((aux_sym_6975 g → Fin (4 * l)) ⊕ (aux_sym_6975 g → Fin (4 * l))) → L :=
    Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ 1)
      (Sum.elim (fun a => 2 ^ g * (N * G.U fun i => (a i : ℕ))) fun a => 2 ^ g * (N * G.U' fun i => (a i : ℕ)))
  refine ⟨fun k => (z k).1, fun a => ⟨mul_assoc (2 ^ g : L) N _ ▸ (p a).1, mul_assoc (2 ^ g : L) N _ ▸ (p' a).1⟩,
    _, inferInstance, x, by simpa using n1, le_antisymm ?_ ?_, ?_⟩
  · have hx : ∀ i, x i ∈ IntermediateField.adjoin (AuxNs187 T) (Set.range x) := fun i =>
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    generalize IntermediateField.adjoin (AuxNs187 T) (Set.range x) = E at hx ⊢
    have d : ∀ (k : ℕ) (a : L), 0 < k → k * a ∈ E → a ∈ E := fun k a hk h => by
      have := mul_mem (inv_mem (natCast_mem E k)) h
      rwa [inv_mul_cancel_left₀ (by exact_mod_cast hk.ne')] at this
    have d2 : ∀ a : L, 2 ^ g * (N * a) ∈ E → a ∈ E := fun a h =>
      d N a aux_sym_5412.pos (d (2 ^ g) _ (by positivity) (by exact_mod_cast h))
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := mem_of_intermediate_field_lem_18 hl s1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inl a)))
    obtain ⟨-, aux_sym_5404⟩ := mem_of_intermediate_field_lem_18 hl t1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inr a)))
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    exacts [d N _ aux_sym_5412.pos (hx (.inl (.inl i))), aux_sym_8407 k, aux_sym_6691 a, aux_sym_5404 a]
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨(i | i) | (a | a), rfl⟩
    · exact mul_mem (natCast_mem _ N) (G.x T ξ i).2
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inr ⟨1, rfl⟩)))
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.a T ξ _).2)
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.b T ξ _).2)
  · rintro ((i | i) | (a | a))
    · exact (aux_sym_5412.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
    · exact (z 1).mono (Nat.zero_le _) (one_le_pow₀ one_le_two)
    · exact (p _).mono (by omega) aux_sym_1186
    · exact (p' _).mono (by omega) aux_sym_1186
end aux_sym_9078.aux_sym_6091.R
end

section
namespace aux_sym_9078.AuxNs2418
open Matrix Complex aux_sym_9078.aux_sym_918
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open aux_sym_9078.aux_sym_6091
open aux_sym_9078.aux_sym_3096 (AuxNs187)
theorem aux_lem_19802 (aux_sym_6922 : auxDef_5028) (aut : F.auxDef_11238) (t0 : complexSumDef_75) : auxDef_6716 := by
  intro g M m n lv R₀ hR h_step_39855 _ _
  refine ⟨1 + (7 + ((8 * M ^ 2 + 7 * Fintype.card (aux_sym_6975 g × aux_sym_6975 g)) + (8 * M ^ 2 + 7 * Fintype.card (aux_sym_6975 g × aux_sym_6975 g)))), (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 h_step_39855.1.aux_sym_1786)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 h_step_39855.1.le.1)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), ?_⟩
  intro L _ _ _ I c₀ S X Z T ξ ev N l G aux_sym_1403 aux_sym_5471 aux_sym_7933 ⟨⟨s1, s2, n1, aux_sym_6544, aux_sym_3994, aux_sym_538⟩, aux_sym_638, aux_sym_4960⟩
  have aux_sym_1102 : 0 < 32 * l ^ 2 := by positivity
  have : NeZero (32 * l ^ 2) := ⟨aux_sym_1102.ne'⟩
  have pr := aux_lem_30912 aux_sym_1102
  have al : Algebra.IsAlgebraic (AuxNs187 T) L := aux_sym_1403.basis.isAlgebraic_field
  have aux_sym_1123 : Countable (AuxNs187 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have aux_sym_9065 : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (AuxNs187 T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  have f1 : (Set.range G.ζ).Finite := (Set.finite_range fun i : Fin (32 * l ^ 2) => G.ζ i.1).subset (by
    rintro _ ⟨k, rfl⟩
    obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := ex (1 / (32 * l ^ 2 : ℕ)) ^ k) (by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm k, _root_.zpow_mul, zpow_natCast, pr.pow_eq_one, _root_.one_zpow])
    exact ⟨⟨i, hi⟩, G.j.injective (by rw [aux_sym_638, aux_sym_638, aux_eq_lem_9779, aux_eq_lem_9779, zpow_natCast, e])⟩)
  have f2 : ∀ (U : AuxStruct24 g → L) τ, (∀ a, G.j (U a) = aux_decl_215 l c₀ τ a) → (Set.range U).Finite := fun U τ h =>
    aux_sym_6397.aux_lem_13734 U (N := (32 * l ^ 2 : ℕ)) (by positivity) fun a b => G.j.injective (by
      rw [h, h]; exact aux_eq_lem_9924 t0 aux_sym_7933 _ _ fun i => ⟨b i, by simp⟩)
  have aux_sym_2616 := ((f1.union (f2 _ _ fun a => (aux_sym_4960 a).1)).union (f2 _ _ fun a => (aux_sym_4960 a).2)).to_subtype
  let E := IntermediateField.adjoin (AuxNs187 T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have e : G.K T ξ = K.restrictScalars (AuxNs187 T) := by
    rw [IntermediateField.adjoin_adjoin_left, AuxStruct27.K, ← Set.union_assoc, ← Set.union_assoc]
  have aux_sym_6275 : FiniteDimensional (AuxNs187 T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have aux_sym_7216 : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have sub := IntermediateField.subset_adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have rk := aux_lem_550 (D := Fin (32 * l ^ 2) × AuxStruct54 g M l × AuxStruct54 g M l) K (fun ι d =>
      (∀ k h, G.j (ι ⟨G.ζ k, h⟩) = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
      (∀ a h, G.j (ι ⟨G.U a, h⟩) = aux_sym_8248 c₀ G.τ d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' a, h⟩) = aux_sym_8248 c₀ G.τ' d.2.2 a)
    (fun ι => by
      obtain ⟨s, hs⟩ := ring_hom_complex_eq_lem_23 aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      have fx : ∀ i, s (G.j (ξ i)) = G.j (ξ i) := fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      obtain ⟨d, hd⟩ := eq_of_ring_hom_complex_lem_52 aux_sym_6922 t0 lv aux_sym_7933 s1 n1 (σ := s) (aux_sym_3994 ▸ fx _) fun c => (aux_sym_538 c).1 ▸ fx _
      obtain ⟨d', hd'⟩ := eq_of_ring_hom_complex_lem_52 aux_sym_6922 t0 lv aux_sym_7933 s2 aux_sym_6544 (σ := s) (aux_sym_3994 ▸ fx _) fun c => (aux_sym_538 c).2 ▸ fx _
      obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
        rw [← map_pow, pr.pow_eq_one, map_one])
      exact ⟨(⟨i, hi⟩, d, d'), fun k h => by rw [hs, aux_sym_638, aux_eq_lem_9779, map_zpow₀, e],
        fun a h => by rw [hs, (aux_sym_4960 a).1, hd], fun a h => by rw [hs, (aux_sym_4960 a).2, hd']⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ ((⟨k, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
      exacts [G.j.injective ((h.1 _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
        G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
  rw [e]
  refine ⟨FiniteDimensional.trans (AuxNs187 T) E K, (Module.finrank_mul_finrank (AuxNs187 T) E K).ge.trans ?_⟩
  have aux_sym_8407 : 32 * l ^ 2 ≤ (X + l) ^ 7 := by
    rw [show (X + l) ^ 7 = (X + l) ^ 5 * (X + l) ^ 2 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ X + l by omega) 5) (Nat.pow_le_pow_left (by omega) 2)
  have aux_sym_6691 : Fintype.card (AuxStruct54 g M l) ≤ (X + l) ^ (8 * M ^ 2 + 7 * Fintype.card (aux_sym_6975 g × aux_sym_6975 g)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_add, pow_mul _ 7]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left aux_sym_8407 _)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
  rw [pow_add, pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul (aux_sym_1403.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul aux_sym_8407 (Nat.mul_le_mul aux_sym_6691 aux_sym_6691)))
end aux_sym_9078.AuxNs2418
end
