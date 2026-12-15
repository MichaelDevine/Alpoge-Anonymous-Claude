module
public import Proofs.CombinatoricsGraph.CurveReductionPointCoreArithmeticLe
public import Proofs.PolynomialRings.CurveReductionRelationsWittSubspaceNs516
public import Proofs.PolynomialRings.CurveReductionPolynomialRingsLePart2

@[expose] public section

noncomputable section

open Arithmetic2.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : IsSubadditiveTensorNorm R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} {i b : ℕ} {σ : WittSubspaceNs8}

private theorem combinatorics_graph_eq_lem_1232 (c : σ.Γ) : PolynomialRingsNs1922 (ι := σ.AbsVariant6) fun _ _ x => WittSubspaceNs8.mvpolyPolyDef_636 x c :=
  fun _ _ _ _ f x => WittSubspaceNs8.polynomial_rings_eq_lem_166 f x c

private theorem combinatorics_graph_eq_lem_6154 (c : σ.Γ) (t : σ.CoreArithmeticStepNs2) : PolynomialRingsNs1922 (ι := σ.AbsVariant6) fun _ _ x => WittSubspaceNs8.coreArithmeticDef_472 x c t :=
  fun _ _ _ _ f x => WittSubspaceNs8.polynomial_rings_eq_lem_3174 f x c t

private theorem combinatorics_graph_prop_lem_444 (c : σ.Γ) :
    PolynomialRingsNs1922 (ι := σ.AbsVariant6) fun _ _ x => σ.derivDef_90 (WittSubspaceNs8.mvpolyPolyDef_636 x) (WittSubspaceNs8.coreArithmeticDef_2572 x) c :=
  WittSubspaceNs8.polynomial_rings_eq_lem_2310 combinatorics_graph_eq_lem_1232 (fun t => combinatorics_graph_eq_lem_6154 σ.polynomial_rings_eq_lem_6236 t) c

private theorem artin_galois_eq_lem_726 {S : Type} [CommRing S] (f : R →+* S) (E : σ.Γ → R[X][Y]) (N : σ.CoreArithmeticStepNs2 → R[X][Y])
    (c : σ.Γ) (k : ℕ) (u u' : R[X][Y]) :
    σ.PolynomialRingsNs66 (fun c => (E c).map (mapRingHom f)) (fun t => (N t).map (mapRingHom f)) c k
        (u.map (mapRingHom f)) (u'.map (mapRingHom f)) ↔
      (E σ.polynomial_rings_eq_lem_6236).map (mapRingHom f) ∣ (u * (N (σ.s c 0) ^ (σ.coreArithmeticDef_362 + 2) * σ.derivDef_90 E N c ^ σ.coreArithmeticDef_362) ^ k -
        σ.coreArithmeticDef_1896 N c (k * σ.coreArithmeticDef_362 ^ 2) u' *
          (σ.coreArithmeticDef_2314 E N c * derivative (E σ.polynomial_rings_eq_lem_6236) ^ (σ.coreArithmeticDef_362 - 1)) ^ k).map (mapRingHom f) := by
  simp only [WittSubspaceNs8.PolynomialRingsNs66]
  rw [WittSubspaceNs8.polynomial_rings_eq_lem_6674, WittSubspaceNs8.polynomial_rings_eq_lem_724, WittSubspaceNs8.polynomial_rings_eq_lem_2518, derivative_map]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]

variable (hG : CoreArithmeticNs3170 G)
include hG

private theorem combinatorics_graph_dvd_lem_18 (h : WittSubspaceNs516 ν (G^[i + 10] b) π ρ) {x : σ.AbsVariant6 → R} {P E : PolynomialRingsStruct126 σ.AbsVariant6}
    (hP : PolynomialRingsNs1922 P) (hE : PolynomialRingsNs1922 E) (hm : (P R x).Monic) (hPs : ν.CombinatoricsGraphNs350.size (P R x) ≤ G^[i] b)
    (h_step_hyp_53932 : ν.CombinatoricsGraphNs350.size (E R x) ≤ G^[i] b) (hd : P B (fun l => ρ (x l)) ∣ E B fun l => ρ (x l)) :
    P A (fun l => π (x l)) ∣ E A fun l => π (x l) := by
  rw [hP R B ρ x, hE R B ρ x] at hd
  rw [hP R A π x, hE R A π x]
  exact h.polynomial_rings_dvd_lem_2 hG hm hPs h_step_hyp_53932 hd

private theorem combinatorics_graph_eq_lem_2998 (h : WittSubspaceNs516 ν (G^[i + 6] b) π ρ) {x : σ.AbsVariant6 → R} {α : Type} [DecidableEq α]
    {d : ℕ} {l : α → CoreArithmeticStruct2 d → σ.AbsVariant6} {v : α → PolynomialRingsStruct126 σ.AbsVariant6} (core_arithmetic_eq_lem_15176 : ∀ a, PolynomialRingsNs1922 (v a))
    (hd : d ≤ G^[i] b) (hx : ∀ w, ν.size (x w) ≤ G^[i] b) (hvs : ∀ a, ν.CombinatoricsGraphNs350.size (v a R x) ≤ G^[i] b)
    (H : CoreArithmeticNs2890 (fun a q => ρ (x (l a q))) fun a => v a B fun w => ρ (x w)) :
    CoreArithmeticNs2890 (fun a q => π (x (l a q))) fun a => v a A fun w => π (x w) := by
  have h_eq_hyp_9594 : (fun a => v a B fun w => ρ (x w)) = fun a => (v a R x).map (mapRingHom ρ) :=
    funext fun a => core_arithmetic_eq_lem_15176 a R B ρ x
  have h_step_hyp_3768 : (fun a => v a A fun w => π (x w)) = fun a => (v a R x).map (mapRingHom π) :=
    funext fun a => core_arithmetic_eq_lem_15176 a R A π x
  rw [h_eq_hyp_9594] at H
  rw [h_step_hyp_3768]
  exact h.polynomial_rings_eq_lem_80 hG hd (fun a q => hx (l a q)) hvs H

theorem WittSubspaceNs516.schemesCurvesDef_22 (h : WittSubspaceNs516 ν (G^[i + 40] b) π ρ) (hσ : σ.CoreArithmeticNs3446 (G^[i] b)) {E : σ.Γ → R[X][Y]}
    {N : σ.CoreArithmeticStepNs2 → R[X][Y]} (hm : (E σ.polynomial_rings_eq_lem_6236).Monic) (hE : ∀ c, ν.CombinatoricsGraphNs350.size (E c) ≤ G^[i] b)
    (hN : ∀ t, ν.CombinatoricsGraphNs350.size (N t) ≤ G^[i] b) {c : σ.Γ} {k : ℕ} (hk : k ≤ G^[i] b) {u u' : R[X][Y]}
    (hu : ν.CombinatoricsGraphNs350.size u ≤ G^[i] b) (hu' : ν.CombinatoricsGraphNs350.size u' ≤ G^[i] b)
    (H : σ.PolynomialRingsNs66 (fun c => (E c).map (mapRingHom ρ)) (fun t => (N t).map (mapRingHom ρ)) c k
      (u.map (mapRingHom ρ)) (u'.map (mapRingHom ρ))) :
    σ.PolynomialRingsNs66 (fun c => (E c).map (mapRingHom π)) (fun t => (N t).map (mapRingHom π)) c k
      (u.map (mapRingHom π)) (u'.map (mapRingHom π)) := by
  have hp : σ.coreArithmeticDef_362 ≤ G^[i + 3] b := hσ.core_arithmetic_le_lem_2126 hG
  have mvpoly_poly_log_height_exists_lem_14 : ν.CombinatoricsGraphNs350.size (σ.derivDef_90 E N c) ≤ G^[i + 14] b := hσ.combinatorics_graph_le_lem_1922 hG hE hN c
  have hwr : ν.CombinatoricsGraphNs350.size (σ.coreArithmeticDef_2314 E N c) ≤ G^[i + 20] b := WittSubspaceNs8.combinatorics_graph_le_lem_1650 hG hE hN c
  have hA : ν.CombinatoricsGraphNs350.size (N (σ.s c 0) ^ (σ.coreArithmeticDef_362 + 2) * σ.derivDef_90 E N c ^ σ.coreArithmeticDef_362) ≤ G^[i + 16] b :=
    ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG
      (hG.up (ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG (hG.up (hN _) (by omega)) (hG.combinatorics_graph_le_lem_26 (hG.combinatorics_graph_le_lem_26 hp))) (by omega))
      (ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG mvpoly_poly_log_height_exists_lem_14 (hG.up hp (by omega)))
  have hB : ν.CombinatoricsGraphNs350.size (u * (N (σ.s c 0) ^ (σ.coreArithmeticDef_362 + 2) * σ.derivDef_90 E N c ^ σ.coreArithmeticDef_362) ^ k) ≤
      G^[i + 18] b :=
    ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hG.up hu (by omega)) (ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG hA (hG.up hk (by omega)))
  have hd : k * σ.coreArithmeticDef_362 ^ 2 ≤ G^[i + 5] b :=
    hG.tensor_liouville_le_lem_8 (hG.up hk (by omega)) (hG.artin_galois_le_of_nat_deg_lem hp (hG.combinatorics_graph_le_lem_30 (by norm_num)))
  have hC : ν.CombinatoricsGraphNs350.size (σ.coreArithmeticDef_1896 N c (k * σ.coreArithmeticDef_362 ^ 2) u') ≤ G^[i + 13] b :=
    WittSubspaceNs8.combinatorics_graph_le_lem_804 hG (i := i + 5) (fun t => hG.up (hN t) (by omega)) c hd (hG.up hu' (by omega))
  have hD : ν.CombinatoricsGraphNs350.size (σ.coreArithmeticDef_2314 E N c * derivative (E σ.polynomial_rings_eq_lem_6236) ^ (σ.coreArithmeticDef_362 - 1)) ≤ G^[i + 21] b :=
    ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG hwr (hG.up (ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG (ν.witt_subspace_eq_of_mvpoly_poly_lem.deriv_coeff_eq_lem_20 hG (hE _))
      (hG.up (hG.combinatorics_graph_le_lem_32 hp) (by omega))) (by omega))
  have hF : ν.CombinatoricsGraphNs350.size (u * (N (σ.s c 0) ^ (σ.coreArithmeticDef_362 + 2) * σ.derivDef_90 E N c ^ σ.coreArithmeticDef_362) ^ k -
      σ.coreArithmeticDef_1896 N c (k * σ.coreArithmeticDef_362 ^ 2) u' *
        (σ.coreArithmeticDef_2314 E N c * derivative (E σ.polynomial_rings_eq_lem_6236) ^ (σ.coreArithmeticDef_362 - 1)) ^ k) ≤ G^[i + 30] b :=
    hG.up (ν.CombinatoricsGraphNs350.combinatorics_graph_le_lem_32 hG (hG.up hB (by omega))
      (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hG.up hC (by omega)) (ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG hD (hG.up hk (by omega))))) (by omega)
  exact (artin_galois_eq_lem_726 π E N c k u u').2
    (h.polynomial_rings_dvd_lem_2 hG (i := i + 30) hm (hG.up (hE _) (by omega)) hF ((artin_galois_eq_lem_726 ρ E N c k u u').1 H))

section Core

variable (h : WittSubspaceNs516 ν (G^[i + 60] b) π ρ) (hσ : σ.CoreArithmeticNs3446 (G^[i] b)) {x : σ.AbsVariant6 → R}
  (hx : ∀ l, ν.size (x l) ≤ G^[i] b) (H : WittSubspaceNs8.Core fun l => ρ (x l))
include h hσ hx H

private theorem deriv_eq_lem_476 (c : σ.Γ) :
    CoreArithmeticNs2890 (fun a q => π (x (.irred c a q))) fun a => polynomial_rings_eq_lem_1032 (WittSubspaceNs8.mvpolyPolyDef_636 (fun l => π (x l)) c)
      (derivative (WittSubspaceNs8.mvpolyPolyDef_636 (fun l => π (x l)) c)) (polynomial_rings_prop_lem_984 A σ.coreArithmeticDef_362 a) %ₘ
        WittSubspaceNs8.mvpolyPolyDef_636 (fun l => π (x l)) c := by
  have hE : ν.CombinatoricsGraphNs350.size (WittSubspaceNs8.mvpolyPolyDef_636 x c) ≤ G^[i + 10] b := hσ.core_arithmetic_le_lem_858 hG hx c
  have hp : σ.coreArithmeticDef_362 ≤ G^[i + 3] b := hσ.core_arithmetic_le_lem_2126 hG
  refine combinatorics_graph_eq_lem_2998 hG (i := i + 42) (h.ideal_prime_eq_zero_lem hG (by omega)) (l := fun a q => .irred c a q)
    (fun a => ((combinatorics_graph_eq_lem_1232 c).polynomial_rings_eq_lem_1032 (combinatorics_graph_eq_lem_1232 c).mvpoly_poly_deriv_mem_lem (PolynomialRingsNs1922.polynomial_rings_prop_lem_984 _ a)).matrix_linear_prop_of_nat_deg_lem
      (combinatorics_graph_eq_lem_1232 c) fun _ _ y => WittSubspaceNs8.nat_deg_eq_lem_10 y c)
    (hG.up (hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i + 1) (by norm_num)) hp) (by omega)) (fun w => hG.up (hx w) (by omega))
    (fun a => ?_) (H.irred c)
  exact ν.witt_subspace_eq_of_mvpoly_poly_lem.combinatorics_graph_le_lem_2078 hG (i := i + 34)
    (ν.combinatorics_graph_le_lem_1010 hG (hG.up hE (by omega)) (ν.witt_subspace_eq_of_mvpoly_poly_lem.deriv_coeff_eq_lem_20 hG hE)
      (ν.combinatorics_graph_le_lem_2836 hG (hG.up hp (by omega)) a))
    (hG.up hE (by omega))

private theorem deriv_dvd_lem_18 (c : σ.Γ) :
    WittSubspaceNs8.mvpolyPolyDef_636 (fun l => π (x l)) c ∣
      WittSubspaceNs8.coreArithmeticDef_472 (fun l => π (x l)) c (σ.s c 0) * WittSubspaceNs8.coreArithmeticDef_290 (fun l => π (x l)) c -
      derivative (WittSubspaceNs8.mvpolyPolyDef_636 (fun l => π (x l)) c) ^ (4 * σ.coreArithmeticDef_362 + 1) := by
  have hE : ν.CombinatoricsGraphNs350.size (WittSubspaceNs8.mvpolyPolyDef_636 x c) ≤ G^[i + 10] b := hσ.core_arithmetic_le_lem_858 hG hx c
  have hp : σ.coreArithmeticDef_362 ≤ G^[i + 3] b := hσ.core_arithmetic_le_lem_2126 hG
  refine combinatorics_graph_dvd_lem_18 hG (i := i + 16) (h.ideal_prime_eq_zero_lem hG (by omega)) (combinatorics_graph_eq_lem_1232 c)
    (((combinatorics_graph_eq_lem_6154 c (σ.s c 0)).mul (PolynomialRingsNs1922.polynomial_rings_eq_lem_4146 fun q => .unit c q)).core_arithmetic_prop_lem_12
      ((combinatorics_graph_eq_lem_1232 c).mvpoly_poly_deriv_mem_lem.pow (4 * σ.coreArithmeticDef_362 + 1))) (WittSubspaceNs8.nat_deg_eq_lem_10 x c) (hG.up hE (by omega)) ?_
    (H.unit c)
  exact ν.CombinatoricsGraphNs350.combinatorics_graph_le_lem_32 hG
    (hG.up (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hσ.core_arithmetic_le_lem_1674 hG hx c _) (hσ.combinatorics_graph_le_lem_1656 hG hx c)) (by omega))
    (ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG (hG.up (ν.witt_subspace_eq_of_mvpoly_poly_lem.deriv_coeff_eq_lem_20 hG hE) (by omega))
      (hG.up (hG.combinatorics_graph_le_lem_26 (hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i + 1) (by norm_num)) hp)) (by omega)))

private theorem combinatorics_graph_eq_lem_1496 (c : σ.Γ) :
    CoreArithmeticNs2890 (fun (_ : Unit) q => π (x (.nonzero c q))) fun _ =>
      (WittSubspaceNs8.coreArithmeticDef_2572 (fun l => π (x l)) (σ.s c 0) *
          σ.derivDef_90 (WittSubspaceNs8.mvpolyPolyDef_636 (fun l => π (x l))) (WittSubspaceNs8.coreArithmeticDef_2572 (fun l => π (x l))) c) %ₘ
        WittSubspaceNs8.mvpolyPolyDef_326 (fun l => π (x l)) := by
  have hE : ∀ c, ν.CombinatoricsGraphNs350.size (WittSubspaceNs8.mvpolyPolyDef_636 x c) ≤ G^[i + 10] b := hσ.core_arithmetic_le_lem_858 hG hx
  have hN : ∀ t, ν.CombinatoricsGraphNs350.size (WittSubspaceNs8.coreArithmeticDef_2572 x t) ≤ G^[i + 10] b := hσ.core_arithmetic_le_lem_1674 hG hx σ.polynomial_rings_eq_lem_6236
  have hp : σ.coreArithmeticDef_362 ≤ G^[i + 3] b := hσ.core_arithmetic_le_lem_2126 hG
  have mvpoly_poly_log_height_exists_lem_14 : ν.CombinatoricsGraphNs350.size (σ.derivDef_90 (WittSubspaceNs8.mvpolyPolyDef_636 x) (WittSubspaceNs8.coreArithmeticDef_2572 x) c) ≤ G^[i + 24] b :=
    (hσ.mono (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl)).combinatorics_graph_le_lem_1922 hG hE hN c
  refine combinatorics_graph_eq_lem_2998 hG (i := i + 33) (h.ideal_prime_eq_zero_lem hG (by omega)) (α := Unit) (l := fun _ q => .nonzero c q)
    (fun _ => ((combinatorics_graph_eq_lem_6154 σ.polynomial_rings_eq_lem_6236 (σ.s c 0)).mul (combinatorics_graph_prop_lem_444 c)).matrix_linear_prop_of_nat_deg_lem
      (combinatorics_graph_eq_lem_1232 σ.polynomial_rings_eq_lem_6236) fun _ _ y => WittSubspaceNs8.nat_deg_eq_lem_10 y σ.polynomial_rings_eq_lem_6236)
    (hG.up (hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i + 2) (by norm_num)) (hG.artin_galois_le_of_nat_deg_lem hp (hG.combinatorics_graph_le_lem_30 (i := i + 1) (by norm_num))))
      (by omega))
    (fun w => hG.up (hx w) (by omega)) (fun _ => ?_) (H.nonzero c)
  exact ν.witt_subspace_eq_of_mvpoly_poly_lem.combinatorics_graph_le_lem_2078 hG (i := i + 25)
    (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hG.up (hN _) (by omega)) mvpoly_poly_log_height_exists_lem_14) (hG.up (hE _) (by omega))

private theorem combinatorics_graph_dvd_lem_22 :
    WittSubspaceNs8.mvpolyPolyDef_326 (fun l => π (x l)) ∣
        WittSubspaceNs8.coreArithmeticDef_2572 (fun l => π (x l)) (σ.s σ.polynomial_rings_eq_lem_6236 1) -
          C X * WittSubspaceNs8.coreArithmeticDef_2572 (fun l => π (x l)) (σ.s σ.polynomial_rings_eq_lem_6236 0) ∧
      WittSubspaceNs8.mvpolyPolyDef_326 (fun l => π (x l)) ∣
        WittSubspaceNs8.coreArithmeticDef_2572 (fun l => π (x l)) (σ.s σ.polynomial_rings_eq_lem_6236 2) -
          Y * WittSubspaceNs8.coreArithmeticDef_2572 (fun l => π (x l)) (σ.s σ.polynomial_rings_eq_lem_6236 0) := by
  have hE : ν.CombinatoricsGraphNs350.size (WittSubspaceNs8.mvpolyPolyDef_326 x) ≤ G^[i + 10] b := hσ.core_arithmetic_le_lem_858 hG hx _
  have hN : ∀ t, ν.CombinatoricsGraphNs350.size (WittSubspaceNs8.coreArithmeticDef_2572 x t) ≤ G^[i + 10] b := hσ.core_arithmetic_le_lem_1674 hG hx σ.polynomial_rings_eq_lem_6236
  constructor
  · refine combinatorics_graph_dvd_lem_18 hG (i := i + 12) (h.ideal_prime_eq_zero_lem hG (by omega)) (combinatorics_graph_eq_lem_1232 σ.polynomial_rings_eq_lem_6236)
      ((combinatorics_graph_eq_lem_6154 _ (σ.s σ.polynomial_rings_eq_lem_6236 1)).core_arithmetic_prop_lem_12 (PolynomialRingsNs1922.polynomial_rings_eq_lem_6188.mul (combinatorics_graph_eq_lem_6154 _ (σ.s σ.polynomial_rings_eq_lem_6236 0))))
      (WittSubspaceNs8.nat_deg_eq_lem_10 x _) (hG.up hE (by omega)) ?_ H.val_fld_3562
    exact ν.CombinatoricsGraphNs350.combinatorics_graph_le_lem_32 hG (hG.up (hN _) (by omega))
      (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (ν.witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4586 hG (ν.core_arithmetic_le_lem_4300 hG (i := i + 9))) (hN _))
  · refine combinatorics_graph_dvd_lem_18 hG (i := i + 12) (h.ideal_prime_eq_zero_lem hG (by omega)) (combinatorics_graph_eq_lem_1232 σ.polynomial_rings_eq_lem_6236)
      ((combinatorics_graph_eq_lem_6154 _ (σ.s σ.polynomial_rings_eq_lem_6236 2)).core_arithmetic_prop_lem_12 (PolynomialRingsNs1922.polynomial_rings_eq_lem_544.mul (combinatorics_graph_eq_lem_6154 _ (σ.s σ.polynomial_rings_eq_lem_6236 0))))
      (WittSubspaceNs8.nat_deg_eq_lem_10 x _) (hG.up hE (by omega)) ?_ H.zmodDef_402
    exact ν.CombinatoricsGraphNs350.combinatorics_graph_le_lem_32 hG (hG.up (hN _) (by omega))
      (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (ν.witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4300 hG (i := i + 9)) (hN _))

private theorem combinatorics_graph_dvd_lem_4 (c : σ.Γ) :
    WittSubspaceNs8.mvpolyPolyDef_326 (fun l => π (x l)) ∣
      σ.coreArithmeticDef_1896 (WittSubspaceNs8.coreArithmeticDef_2572 (fun l => π (x l))) c σ.coreArithmeticDef_362 (WittSubspaceNs8.mvpolyPolyDef_636 (fun l => π (x l)) c) := by
  have hE : ∀ c, ν.CombinatoricsGraphNs350.size (WittSubspaceNs8.mvpolyPolyDef_636 x c) ≤ G^[i + 10] b := hσ.core_arithmetic_le_lem_858 hG hx
  refine combinatorics_graph_dvd_lem_18 hG (i := i + 18) (h.ideal_prime_eq_zero_lem hG (by omega)) (combinatorics_graph_eq_lem_1232 σ.polynomial_rings_eq_lem_6236)
    (WittSubspaceNs8.polynomial_rings_eq_lem_4850 (fun t => combinatorics_graph_eq_lem_6154 σ.polynomial_rings_eq_lem_6236 t) (combinatorics_graph_eq_lem_1232 c) c σ.coreArithmeticDef_362)
    (WittSubspaceNs8.nat_deg_eq_lem_10 x _) (hG.up (hE _) (by omega)) ?_ (H.eqn c)
  exact WittSubspaceNs8.combinatorics_graph_le_lem_804 hG (hσ.core_arithmetic_le_lem_1674 hG hx σ.polynomial_rings_eq_lem_6236) c (hG.up (hσ.core_arithmetic_le_lem_2126 hG) (by omega)) (hE c)

private theorem combinatorics_graph_eq_lem_1892 (c : σ.Γ) (t : σ.CoreArithmeticStepNs2) :
    σ.PolynomialRingsNs66 (WittSubspaceNs8.mvpolyPolyDef_636 (fun l => π (x l))) (WittSubspaceNs8.coreArithmeticDef_2572 (fun l => π (x l))) c (σ.wt t)
      (WittSubspaceNs8.coreArithmeticDef_2572 (fun l => π (x l)) t) (WittSubspaceNs8.coreArithmeticDef_472 (fun l => π (x l)) c t) := by
  have h_eq_hyp_9594 : WittSubspaceNs8.mvpolyPolyDef_636 (fun l => ρ (x l)) = fun c => (WittSubspaceNs8.mvpolyPolyDef_636 x c).map (mapRingHom ρ) :=
    funext fun c => WittSubspaceNs8.polynomial_rings_eq_lem_166 ρ x c
  have h_norm_hyp_54 : WittSubspaceNs8.coreArithmeticDef_2572 (fun l => ρ (x l)) = fun t => (WittSubspaceNs8.coreArithmeticDef_2572 x t).map (mapRingHom ρ) :=
    funext fun t => WittSubspaceNs8.polynomial_rings_eq_lem_3174 ρ x _ t
  have h_step_hyp_3768 : WittSubspaceNs8.mvpolyPolyDef_636 (fun l => π (x l)) = fun c => (WittSubspaceNs8.mvpolyPolyDef_636 x c).map (mapRingHom π) :=
    funext fun c => WittSubspaceNs8.polynomial_rings_eq_lem_166 π x c
  have h_step_hyp_9280 : WittSubspaceNs8.coreArithmeticDef_2572 (fun l => π (x l)) = fun t => (WittSubspaceNs8.coreArithmeticDef_2572 x t).map (mapRingHom π) :=
    funext fun t => WittSubspaceNs8.polynomial_rings_eq_lem_3174 π x _ t
  have H' := H.transition c t
  rw [h_eq_hyp_9594, h_norm_hyp_54, WittSubspaceNs8.polynomial_rings_eq_lem_3174] at H'
  rw [h_step_hyp_3768, h_step_hyp_9280, WittSubspaceNs8.polynomial_rings_eq_lem_3174]
  exact (h.ideal_prime_eq_zero_lem hG (i := i + 50) (by omega)).schemesCurvesDef_22 hG (i := i + 10) (hσ.mono (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl))
    (WittSubspaceNs8.nat_deg_eq_lem_10 x _) (hσ.core_arithmetic_le_lem_858 hG hx) (hσ.core_arithmetic_le_lem_1674 hG hx _) (hG.up (hσ.weight t) (by omega))
    (hσ.core_arithmetic_le_lem_1674 hG hx _ t) (hσ.core_arithmetic_le_lem_1674 hG hx c t) H'

private theorem sum_dvd_lem_6 (k : Fin 2) (j : Fin 3) :
    WittSubspaceNs8.mvpolyPolyDef_326 (fun l => π (x l)) ∣
      WittSubspaceNs8.coreArithmeticDef_2572 (fun l => π (x l)) (σ.s (σ.base k) j) ^ (4 * σ.coreArithmeticDef_362 + 1) -
      ∑ k', σ.coreArithmeticDef_1896 (WittSubspaceNs8.coreArithmeticDef_2572 (fun l => π (x l))) (σ.base k') (3 * σ.coreArithmeticDef_362 + 1)
          (WittSubspaceNs8.coreArithmeticDef_1020 (fun l => π (x l)) k j k') *
        (WittSubspaceNs8.coreArithmeticDef_2572 (fun l => π (x l)) (σ.s (σ.base k') 0) *
          σ.derivDef_90 (WittSubspaceNs8.mvpolyPolyDef_636 (fun l => π (x l))) (WittSubspaceNs8.coreArithmeticDef_2572 (fun l => π (x l))) (σ.base k')) := by
  have hE : ∀ c, ν.CombinatoricsGraphNs350.size (WittSubspaceNs8.mvpolyPolyDef_636 x c) ≤ G^[i + 10] b := hσ.core_arithmetic_le_lem_858 hG hx
  have hN : ∀ t, ν.CombinatoricsGraphNs350.size (WittSubspaceNs8.coreArithmeticDef_2572 x t) ≤ G^[i + 10] b := hσ.core_arithmetic_le_lem_1674 hG hx σ.polynomial_rings_eq_lem_6236
  have hp : σ.coreArithmeticDef_362 ≤ G^[i + 3] b := hσ.core_arithmetic_le_lem_2126 hG
  have mvpoly_poly_log_height_exists_lem_14 : ∀ c, ν.CombinatoricsGraphNs350.size (σ.derivDef_90 (WittSubspaceNs8.mvpolyPolyDef_636 x) (WittSubspaceNs8.coreArithmeticDef_2572 x) c) ≤ G^[i + 24] b :=
    (hσ.mono (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl)).combinatorics_graph_le_lem_1922 hG hE hN
  have h3 : 3 * σ.coreArithmeticDef_362 + 1 ≤ G^[i + 10] b :=
    hG.up (hG.combinatorics_graph_le_lem_26 (hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i + 1) (by norm_num)) hp)) (by omega)
  refine combinatorics_graph_dvd_lem_18 hG (i := i + 28) (h.ideal_prime_eq_zero_lem hG (by omega)) (combinatorics_graph_eq_lem_1232 σ.polynomial_rings_eq_lem_6236)
    (((combinatorics_graph_eq_lem_6154 _ (σ.s (σ.base k) j)).pow (4 * σ.coreArithmeticDef_362 + 1)).core_arithmetic_prop_lem_12 (PolynomialRingsNs1922.core_arithmetic_prop_lem_8 Finset.univ fun k' _ =>
      (WittSubspaceNs8.polynomial_rings_eq_lem_4850 (fun t => combinatorics_graph_eq_lem_6154 σ.polynomial_rings_eq_lem_6236 t) (PolynomialRingsNs1922.polynomial_rings_eq_lem_4146 fun q => .cover k j k' q)
        (σ.base k') (3 * σ.coreArithmeticDef_362 + 1)).mul ((combinatorics_graph_eq_lem_6154 _ (σ.s (σ.base k') 0)).mul (combinatorics_graph_prop_lem_444 (σ.base k')))))
    (WittSubspaceNs8.nat_deg_eq_lem_10 x _) (hG.up (hE _) (by omega)) ?_ (H.cover k j)
  have hcard : (Finset.univ : Finset (Fin 2)).card ≤ G^[i + 26] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.combinatorics_graph_le_lem_30 (by norm_num)
  refine ν.CombinatoricsGraphNs350.combinatorics_graph_le_lem_32 hG (hG.up (ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG (hN _)
    (hG.up (hG.combinatorics_graph_le_lem_26 (hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i + 1) (by norm_num)) hp)) (by omega))) (by omega))
    (ν.CombinatoricsGraphNs350.log_card_sum_le_lem_2 hG hcard fun k' _ => ?_)
  exact ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG
    (hG.up (WittSubspaceNs8.combinatorics_graph_le_lem_804 hG hN (σ.base k') h3 (hσ.combinatorics_graph_le_lem_1472 hG hx k j k')) (by omega))
    (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hG.up (hN _) (by omega)) (mvpoly_poly_log_height_exists_lem_14 _))

private theorem combinatorics_graph_le_lem_2114 : σ.IsDerivAbsDvdPred (WittSubspaceNs8.mvpolyPolyDef_636 (fun l => π (x l))) (WittSubspaceNs8.coreArithmeticDef_2572 (fun l => π (x l))) := by
  have hN : ∀ t, ν.CombinatoricsGraphNs350.size (WittSubspaceNs8.coreArithmeticDef_2572 x t) ≤ G^[i + 10] b := hσ.core_arithmetic_le_lem_1674 hG hx σ.polynomial_rings_eq_lem_6236
  have hE : ν.CombinatoricsGraphNs350.size (WittSubspaceNs8.mvpolyPolyDef_326 x) ≤ G^[i + 10] b := hσ.core_arithmetic_le_lem_858 hG hx _
  have hp : σ.coreArithmeticDef_362 ≤ G^[i + 3] b := hσ.core_arithmetic_le_lem_2126 hG
  have hn : ∀ {e : ℕ}, e ≤ 1000 → e ≤ G^[i + 10] b := fun he => hG.combinatorics_graph_le_lem_30 (i := i + 8) he
  refine combinatorics_graph_dvd_lem_18 hG (i := i + 19) (h.ideal_prime_eq_zero_lem hG (by omega)) (combinatorics_graph_eq_lem_1232 σ.polynomial_rings_eq_lem_6236)
    (((combinatorics_graph_eq_lem_6154 _ (σ.s (σ.base 1) 0)).pow 19).core_arithmetic_prop_lem_12
      (((combinatorics_graph_eq_lem_6154 _ (σ.inf 0)).mul ((combinatorics_graph_eq_lem_6154 _ (σ.s σ.polynomial_rings_eq_lem_6236 0)).pow 9)).add
        ((combinatorics_graph_eq_lem_6154 _ (σ.inf 1)).mul (((combinatorics_graph_eq_lem_6154 _ (σ.s σ.polynomial_rings_eq_lem_6236 0)).pow 8).mul
          ((combinatorics_graph_eq_lem_1232 σ.polynomial_rings_eq_lem_6236).mvpoly_poly_deriv_mem_lem.pow (4 * σ.coreArithmeticDef_362))))))
    (WittSubspaceNs8.nat_deg_eq_lem_10 x _) (hG.up hE (by omega)) ?_ H.inf
  exact ν.CombinatoricsGraphNs350.combinatorics_graph_le_lem_32 hG (hG.up (ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG (hN _) (hn (by norm_num))) (by omega))
    (hG.up (ν.CombinatoricsGraphNs350.log_le_lem_14 hG
      (hG.up (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hG.up (hN _) (by omega)) (ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG (hN _) (hn (by norm_num))))
        (by omega))
      (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hG.up (hN _) (by omega)) (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG
        (hG.up (ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG (hN _) (hn (by norm_num))) (by omega))
        (ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG (ν.witt_subspace_eq_of_mvpoly_poly_lem.deriv_coeff_eq_lem_20 hG hE)
          (hG.up (hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i + 1) (by norm_num)) hp) (by omega))))))
      (by omega))

end Core

theorem WittSubspaceNs516.matrix_linear_prop_of_matrix_lem (h : WittSubspaceNs516 ν (G^[i + 60] b) π ρ) (hσ : σ.CoreArithmeticNs3446 (G^[i] b)) {x : σ.AbsVariant6 → R}
    (hx : ∀ l, ν.size (x l) ≤ G^[i] b) (H : WittSubspaceNs8.Core fun l => ρ (x l)) : WittSubspaceNs8.Core fun l => π (x l) :=
  ⟨deriv_eq_lem_476 hG h hσ hx H, deriv_dvd_lem_18 hG h hσ hx H, combinatorics_graph_eq_lem_1496 hG h hσ hx H, (combinatorics_graph_dvd_lem_22 hG h hσ hx H).1,
    (combinatorics_graph_dvd_lem_22 hG h hσ hx H).2, combinatorics_graph_dvd_lem_4 hG h hσ hx H, combinatorics_graph_eq_lem_1892 hG h hσ hx H, sum_dvd_lem_6 hG h hσ hx H,
    combinatorics_graph_le_lem_2114 hG h hσ hx H⟩

end Arithmetic2.CurveReduction
