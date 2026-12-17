import Proofs.MvPolynomial.MvpolyComplexDeriv6
import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.General.AuxLemmas1636
import Proofs.Matrix.MatrixSubgroupComplexEq8

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.AuxNs6332.aux_sym_10287
open MvPolynomial aux_sym_4729.K aux_sym_4729.K.P Metric aux_sym_4729.aux_sym_6445
open aux_sym_9078 (aux_sym_5591)
variable {κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq κ] {k d R : ℕ} {Y : Set (κ → ℂ)} {Y' : Set (μ → ℂ)}

def aux_decl_444 (c : μ × aux_sym_5412 κ k → ℂ) (m : μ) : MvPolynomial κ ℂ := aux_sym_9551 fun w => c (m, w)
def aux_sym_3308 (g : aux_sym_5412 κ d → ℂ) (q : (κ → ℂ) × (κ → ℂ)) : ℂ :=
  ∑ i, (∑ w, g w * ((w i).1 : ℂ) * ∏ l, q.1 l ^ ((w l).1 - (Finsupp.single i 1 : κ →₀ ℕ) l)) * q.2 i
theorem aux_eq_lem_14565 (g : aux_sym_5412 κ d → ℂ) (x v : κ → ℂ) : ∑ i, eval x (pderiv i (aux_sym_9551 g)) * v i = aux_sym_3308 g (x, v) :=
  Finset.sum_congr rfl fun i _ => by simp [aux_sym_9551, aux_sym_1403, pderiv_monomial, eval_monomial, Finsupp.prod_fintype]
theorem aux_iff_lem_2044 (g : aux_sym_5412 κ d → ℂ) : (aux_sym_9551 g).IsHomogeneous k ↔ ∀ w, (aux_sym_1403 w).degree ≠ k → g w = 0 := by
  refine ⟨fun h w n => (coeff_eq_lem_174 g w).symm.trans (h.coeff_eq_zero n), fun h m n => ?_⟩
  by_cases q : m ∈ Set.range (aux_sym_1403 : aux_sym_5412 κ d → _)
  · obtain ⟨w, rfl⟩ := q
    exact by_contra fun e => n ((coeff_eq_lem_174 g w).trans (h w fun q => e (by rw [Finsupp.degree_eq_weight_one] at q; exact q)))
  · exact (n (coeff_eq_zero_lem_10 g q)).elim
theorem mvpoly_eval_iff_lem_4 (h : vanishingIdeal ℂ Y = Ideal.span {f ∈ vanishingIdeal ℂ Y | f.totalDegree ≤ d}) {x} (m : x ∈ Y) (v : κ → ℂ) :
    (∀ G ∈ vanishingIdeal ℂ Y, ∑ i, eval x (pderiv i G) * v i = 0) ↔
      ∀ g : aux_sym_5412 κ d → ℂ, (∀ y, y ∈ Y → eval y (aux_sym_9551 g) = 0) → aux_sym_3308 g (x, v) = 0 := by
  refine ⟨fun u g z => (aux_eq_lem_14565 g x v).symm.trans (u _ z), fun u G z => ?_⟩
  rw [h] at z
  suffices eval x G = 0 ∧ _ from this.2
  induction z using Submodule.span_induction with
  | mem f t => exact ⟨t.1 x m, coeff_eq_of_mvpoly_lem_9 t.2 ▸ (aux_eq_lem_14565 _ x v).trans (u _ ((coeff_eq_of_mvpoly_lem_9 t.2).symm ▸ t.1))⟩
  | zero => simp
  | add f g _ _ a b => simp only [map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero, and_self]
  | smul f g _ a => simp only [smul_eq_mul, Derivation.leibniz, map_add, map_mul, a.1, mul_zero, zero_mul, add_zero, mul_assoc,
      ← Finset.mul_sum, a.2, and_self]

theorem complex_of_card_lem (b : aux_sym_6058 R) (n : Fintype.card κ ≤ R) (n' : Fintype.card μ ≤ R) (l : k ≤ R) (y : aux_sym_7604 R (· ∈ Y)) (y' : aux_sym_7604 R (· ∈ Y')) :
    aux_sym_7604 (A 6 R) fun c : μ × aux_sym_5412 κ k → ℂ => aux_sym_8606 Y Y' k (aux_decl_444 c) := by
  have aux_sym_8407 : aux_sym_6058 (A 1 R) := b.trans (P.aux_le_lem_2368 1 R)
  have I := by
    have : aux_sym_2733 (aux_sym_4813 b) (Fintype.card κ) 0 := ⟨n⟩
    have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 b) y).comp
    exact ((AuxNs366.aux_sym_407 Unit κ (A 1 R) (fun p => p.2 ∈ Y) () aux_sym_8407 (Nat.zero_le _) (n.trans (P.aux_le_lem_2368 1 R)) (aux_lem_3209 b)).2 _ (Set.mem_insert _ _)).1
  rw [aux_eq_lem_9196] at I
  have aux_sym_7089 : aux_sym_6058 (A 5 R) := b.trans (P.aux_le_lem_2368 5 R)
  have : aux_sym_2733 (aux_sym_4813 aux_sym_7089) R 0 := ⟨P.aux_le_lem_2368 5 R⟩
  have : aux_sym_2733 (aux_sym_4813 aux_sym_7089) (Fintype.card κ) 0 := ⟨n.trans (P.aux_le_lem_2368 5 R)⟩
  have : aux_sym_2733 (aux_sym_4813 aux_sym_7089) (Fintype.card μ) 0 := ⟨n'.trans (P.aux_le_lem_2368 5 R)⟩
  have : aux_sym_2733 (aux_sym_4813 aux_sym_7089) k 0 := ⟨l.trans (P.aux_le_lem_2368 5 R)⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 aux_sym_7089) y).comp
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 aux_sym_7089) y').comp
  have h1 : aux_sym_360 ℂ (aux_sym_4813 aux_sym_7089) (fun p : (μ × aux_sym_5412 κ k → ℂ) × (κ → ℂ) => AuxNs283 (aux_decl_444 p.1) p.2) 30 :=
    aux_sym_360.aux_decl_314 (f := fun p m => eval p.2 (aux_sym_9551 fun w => p.1 (m, w))) ⟨aux_sym_5 _ _ _, aux_sym_68 _ _⟩ fun _ => rfl
  have h2 : ∀ d [aux_sym_2733 (aux_sym_4813 aux_sym_7089) d 0], aux_sym_360 ℂ (aux_sym_4813 aux_sym_7089) (fun p : (aux_sym_5412 κ d → ℂ) × (κ → ℂ) × (κ → ℂ) => aux_sym_3308 p.1 p.2) 30 := fun d _ =>
    ⟨aux_sym_5 _ _ _, by unfold aux_sym_3308; exact aux_sym_68 _ _⟩
  have := aux_sym_360.comp₂ (g := fun (c : μ × aux_sym_5412 κ k → ℂ) x => AuxNs283 (aux_decl_444 c) x) h1
  have := aux_sym_360.comp₂ (g := fun g (q : (κ → ℂ) × (κ → ℂ)) => aux_sym_3308 g q) (h2 k)
  have := aux_sym_360.comp₂ (g := fun g (q : (κ → ℂ) × (κ → ℂ)) => aux_sym_3308 g q) (h2 (A 5 R))
  have h3 : aux_sym_7622 auxDef_12410 (aux_sym_4813 aux_sym_7089) (fun _ (q : (κ → ℂ) × (κ → ℂ)) => ∀ g : aux_sym_5412 κ (A 5 R) → ℂ, (∀ y, y ∈ Y → eval y (aux_sym_9551 g) = 0) →
      aux_sym_3308 g q = 0) 60 := ⟨aux_sym_5 _ _ _, aux_sym_10488 _ _⟩
  obtain ⟨T, hT⟩ : ∃ T : (κ → ℂ) × (κ → ℂ) → Prop, ∀ q, T q ↔ ∀ g : aux_sym_5412 κ (A 5 R) → ℂ, (∀ y, y ∈ Y → eval y (aux_sym_9551 g) = 0) →
      aux_sym_3308 g q = 0 := ⟨_, fun _ => .rfl⟩
  have := (h3.aux_decl_314 (S' := fun _ q => T q) fun _ => hT).comp
  have h4 : aux_sym_7622 auxDef_12410 (aux_sym_4813 aux_sym_7089) (fun _ (c : μ × aux_sym_5412 κ k → ℂ) => (∀ m w, (aux_sym_1403 w).degree ≠ k → c (m, w) = 0) ∧
      ((∀ x, x ∈ Y → AuxNs283 (aux_decl_444 c) x ∈ Y') ∧ ∀ q, q ∈ Y' → ∃ x, x ∈ Y ∧ AuxNs283 (aux_decl_444 c) x = q) ∧
      (∀ x, x ∈ Y → ∀ x', x' ∈ Y → (∃ s : ℂ, ¬s = 0 ∧ AuxNs283 (aux_decl_444 c) x' = s • AuxNs283 (aux_decl_444 c) x) → ∃ s : ℂ, ¬s = 0 ∧ x' = s • x) ∧
      ∀ q : (κ → ℂ) × (κ → ℂ), q.1 ∈ Y → T q → (∀ m, aux_sym_3308 (fun w => c (m, w)) q = 0) → q.2 = 0) 99 := ⟨aux_sym_5 _ _ _, aux_lem_13881 _ _⟩
  refine aux_lem_13039 (h4.aux_decl_314 (S' := fun _ c => aux_sym_8606 Y Y' k (aux_decl_444 c)) fun _ c => ⟨fun g => ⟨fun m => (aux_iff_lem_2044 _).1 (g.hom m), ⟨fun x m => g.im ▸ ⟨x, m, rfl⟩, fun q m => by rwa [← g.im] at m⟩,
    g.inj, fun q m t z => g.aux_sym_8220 _ m _ ((mvpoly_eval_iff_lem_4 I m _).2 ((hT q).1 t)) fun j => (aux_eq_lem_14565 _ _ _).trans (z j)⟩, fun ⟨g1, g2, aux_sym_8244, aux_sym_10718⟩ =>
    ⟨fun m => (aux_iff_lem_2044 _).2 (g1 m), Set.Subset.antisymm (Set.image_subset_iff.2 g2.1) g2.2, aux_sym_8244, fun x m w t z =>
      aux_sym_10718 (x, w) m ((hT _).2 ((mvpoly_eval_iff_lem_4 I m _).1 t)) fun j => (aux_eq_lem_14565 _ _ _).symm.trans (z j)⟩⟩).h ((aux_le_lem_1210 aux_sym_7089 99).trans_eq (aux_eq_lem_9196 1 5 R))

theorem aux_sym_378 (x : κ → ℂ) (m : μ) : ∃ P : MvPolynomial (μ × aux_sym_5412 κ k) ℂ, ∀ c, eval c P = AuxNs283 (aux_decl_444 c) x m :=
  ⟨∑ w, X (m, w) * C (∏ i, x i ^ (w i).1), fun c => by simp [AuxNs283, aux_decl_444, eval_sum_eq_lem_15]⟩

theorem small (aux_sym_8474 : mvpolyComplexDef_11) (aux_sym_4091 : auxDef_2806) (b : aux_sym_6058 R) (n : Fintype.card κ ≤ R) (n' : Fintype.card μ ≤ R) (l : k ≤ R) (y : aux_sym_7604 R (· ∈ Y))
    (y' : aux_sym_7604 R (· ∈ Y')) (z : 0 ∉ Y') {a₀} (g₀ : aux_sym_8606 Y Y' k a₀) (aux_sym_5923 : ∀ c : ℂ → μ × aux_sym_5412 κ k → ℂ, DifferentiableOn ℂ c (ball 0 1) →
      (∀ t ∈ ball (0 : ℂ) 1, aux_sym_8606 Y Y' k (aux_decl_444 (c t))) → ∀ x ∈ Y, ∃ e : ℂ, HasDerivAt (fun t => AuxNs283 (aux_decl_444 (c t)) x) (e • AuxNs283 (aux_decl_444 (c 0)) x) 0) :
    ∃ a : μ → MvPolynomial κ ℂ, (∀ m, (a m).IsHomogeneous k ∧ AuxNs30 (A 90 R) (a m)) ∧ ∀ x ∈ Y, aux_sym_5591 (AuxNs283 a₀ x) (AuxNs283 a x) := by
  have G := complex_of_card_lem b n n' l y y'
  obtain ⟨c₀, rfl⟩ : ∃ c₀ : μ × aux_sym_5412 κ k → ℂ, a₀ = aux_decl_444 c₀ :=
    ⟨fun p => (a₀ p.1).coeff (aux_sym_1403 p.2), funext fun m => (coeff_eq_of_mvpoly_lem_9 (g₀.hom m).totalDegree_le).symm⟩
  have B : ∀ j, aux_sym_6058 (A j R) := fun j => b.trans (P.aux_le_lem_2368 j R)
  have aux_sym_6199 : ∀ j, 6 ≤ j → aux_sym_7622 auxDef_12410 (aux_sym_4813 (B j)) (fun _ (c : μ × aux_sym_5412 κ k → ℂ) => aux_sym_8606 Y Y' k (aux_decl_444 c)) 9 ∧ (∀ m, aux_sym_360 ℂ (aux_sym_4813 (B j))
      (fun p : (μ × aux_sym_5412 κ k → ℂ) × (κ → ℂ) => AuxNs283 (aux_decl_444 p.1) p.2 m) 30) ∧ aux_sym_2733 (aux_sym_4813 (B j)) (aux_decl_368 ℂ (μ × aux_sym_5412 κ k → ℂ)) 9 ∧
      aux_sym_2733 (aux_sym_4813 (B j)) (Fintype.card κ) 0 ∧ aux_sym_2733 (aux_sym_4813 (B j)) k 0 := fun j o => by
    have : aux_sym_2733 (aux_sym_4813 (B j)) (Fintype.card κ) 0 := ⟨n.trans (P.aux_le_lem_2368 j R)⟩
    have : aux_sym_2733 (aux_sym_4813 (B j)) (Fintype.card μ) 0 := ⟨n'.trans (P.aux_le_lem_2368 j R)⟩
    have : aux_sym_2733 (aux_sym_4813 (B j)) k 0 := ⟨l.trans (P.aux_le_lem_2368 j R)⟩
    exact ⟨⟨aux_sym_5 _ _ _, aux_lem_13039 G ((aux_le_lem_6523 o R).trans ((aux_sym_4813 (B j)).up (Nat.zero_le 9)))⟩, fun m =>
      aux_sym_360.aux_decl_314 (f := fun p : (μ × aux_sym_5412 κ k → ℂ) × (κ → ℂ) => eval p.2 (aux_sym_9551 fun w => p.1 (m, w))) ⟨aux_sym_5 _ _ _, aux_sym_68 _ _⟩ fun _ => rfl, ⟨aux_sym_5 _ _ _⟩, inferInstance, inferInstance⟩
  have val : ∀ x ∈ Y, auxDef_6426 ℂ (A 16 R) x → ∀ i j, AuxNs283 (aux_decl_444 c₀) x j ≠ 0 → aux_sym_1701 (A 20 R) (AuxNs283 (aux_decl_444 c₀) x i / AuxNs283 (aux_decl_444 c₀) x j) := fun x m s i j e => by
    obtain ⟨aux_sym_5336, aux_sym_5555, _, _, _⟩ := aux_sym_6199 16 (by omega)
    have := aux_sym_5336.comp
    have := aux_sym_360.comp₂ (g := fun (c : μ × aux_sym_5412 κ k → ℂ) x => AuxNs283 (aux_decl_444 c) x i) (aux_sym_5555 i)
    have := aux_sym_360.comp₂ (g := fun (c : μ × aux_sym_5412 κ k → ℂ) x => AuxNs283 (aux_decl_444 c) x j) (aux_sym_5555 j)
    have D : aux_sym_7604 (A 1 (A 16 R)) fun p : (κ → ℂ) × ℂ => ∃ c : μ × aux_sym_5412 κ k → ℂ, aux_sym_8606 Y Y' k (aux_decl_444 c) ∧ ¬AuxNs283 (aux_decl_444 c) p.1 j = 0 ∧
      p.2 * AuxNs283 (aux_decl_444 c) p.1 j = AuxNs283 (aux_decl_444 c) p.1 i := aux_lem_3209 (B 16)
    have c1 : aux_decl_368 ℂ (κ → ℂ) ≤ A 1 (A 16 R) := aux_le_lem_3231 (B 16) _
    have c2 : aux_decl_368 ℂ ℂ ≤ A 1 (A 16 R) := aux_le_lem_3231 (B 16) _
    rw [aux_eq_lem_9196] at D c1 c2
    have := ((AuxNs366.aux_lem_6471 _ _ _ (B _) c1 c2 _ D () x (AuxNs283 (aux_decl_444 c₀) x i / AuxNs283 (aux_decl_444 c₀) x j) ⟨c₀, g₀, e, div_mul_cancel₀ _ e⟩).2 ?_).1
    · rw [aux_eq_lem_9196] at this
      exact aux_eq_lem_9196 1 19 R ▸ AuxNs366.aux_sym_8548.1 _ _ _ (B _) (c1.trans (aux_le_lem_6523 (by omega) R)) (c2.trans (aux_le_lem_6523 (by omega) R)) _ _
        (aux_lem_30636 s (aux_le_lem_6523 (by omega) R)) this ()
    by_contra t
    obtain ⟨P, p2⟩ := aux_sym_378 (k := k) x i
    obtain ⟨Q, aux_sym_1492⟩ := aux_sym_378 (k := k) x j
    obtain ⟨γ, r2, aux_sym_1252, e1, aux_sym_8663⟩ := aux_sym_8474 _ _ _ P Q (B _) G (by simpa only [p2, aux_sym_1492] using t)
    obtain ⟨e, h⟩ := aux_sym_5923 γ r2 aux_sym_1252 x m
    simp only [p2, aux_sym_1492] at aux_sym_8663 e1
    exact aux_sym_8663 ((((hasDerivAt_pi.1 h i).div (hasDerivAt_pi.1 h j) e1).deriv).trans (by simp only [Pi.smul_apply, smul_eq_mul]; ring))
  obtain ⟨aux_sym_5336, aux_sym_5555, _, _, _⟩ := aux_sym_6199 20 (by omega)
  have := aux_sym_5336.comp
  have : ∀ p : {p : (κ → ℂ) × ℂ × μ × μ // auxDef_6426 ℂ (A 20 R) p.1 ∧ aux_sym_1701 (A 20 R) p.2.1 ∧ p.2.1 * AuxNs283 (aux_decl_444 c₀) p.1 p.2.2.2 = AuxNs283 (aux_decl_444 c₀) p.1 p.2.2.1},
      aux_sym_7622 auxDef_12410 (aux_sym_4813 (B 20)) (fun _ (c : Unit × (μ × aux_sym_5412 κ k → ℂ)) => p.1.2.1 * AuxNs283 (aux_decl_444 c.2) p.1.1 p.1.2.2.2 = AuxNs283 (aux_decl_444 c.2) p.1.1 p.1.2.2.1) 50 := by
    rintro ⟨⟨x, w, i, j⟩, s1, s2, -⟩
    have : aux_sym_8737 ℂ (aux_sym_4813 (B 20)) x 0 := ⟨s1⟩
    have : aux_sym_8737 ℂ (aux_sym_4813 (B 20)) w 0 := ⟨fun _ => s2⟩
    have := aux_sym_360.comp₂ (g := fun (c : μ × aux_sym_5412 κ k → ℂ) x => AuxNs283 (aux_decl_444 c) x i) (aux_sym_5555 i)
    have := aux_sym_360.comp₂ (g := fun (c : μ × aux_sym_5412 κ k → ℂ) x => AuxNs283 (aux_decl_444 c) x j) (aux_sym_5555 j)
    exact ⟨aux_sym_5 _ _ _, aux_sym_10488 _ _⟩
  have D := aux_lem_3209 (B 20) (h := aux_sym_7622.aux_decl_400 (S := fun _ (c : Unit × (μ × aux_sym_5412 κ k → ℂ)) => aux_sym_8606 Y Y' k (aux_decl_444 c.2)) (h' := aux_sym_7622.h_step_20909 (h := this)))
  have c1 : aux_decl_368 ℂ (μ × aux_sym_5412 κ k → ℂ) ≤ A 1 (A 20 R) := aux_le_lem_3231 (B 20) _
  have c2 : Fintype.card κ * k ≤ A 1 (A 20 R) := aux_le_lem_3231 (B 20) _
  rw [aux_eq_lem_9196] at D c1 c2
  obtain ⟨c, ⟨g, h⟩, r⟩ := (AuxNs366.aux_lem_6471 Unit _ _ (B _) (Nat.zero_le _) c1 _ D () () c₀ ⟨g₀, fun p => p.2.2.2⟩).1
  rw [aux_eq_lem_9196] at r
  have s := AuxNs366.aux_sym_8548.1 _ _ _ (B _) (Nat.zero_le _) (c1.trans (aux_le_lem_6523 (by omega) R)) _ _ (fun j => Empty.elim j) r
  rw [aux_eq_lem_9196] at s
  have nz : ∀ {a}, aux_sym_8606 Y Y' k a → ∀ x ∈ Y, ∃ j, AuxNs283 a x j ≠ 0 := fun g x m => Function.ne_iff.1 fun e => z (g.im ▸ ⟨x, m, e⟩)
  refine ⟨aux_decl_444 c, fun m => ⟨g.hom m, of_card_lem_56 (fun w => aux_lem_7231 (s ((m, w), ())) (aux_le_lem_6523 (by omega) R)) (c2.trans (aux_le_lem_6523 (by omega) R))⟩, fun x m => ?_⟩
  have aux_sym_6281 : ∀ i j, AuxNs283 (aux_decl_444 c₀) x i * AuxNs283 (aux_decl_444 c) x j = AuxNs283 (aux_decl_444 c₀) x j * AuxNs283 (aux_decl_444 c) x i := fun i j => by
    obtain ⟨_, _, _, _, _⟩ := aux_sym_6199 6 le_rfl
    have := aux_sym_4091 κ (A 7 R) (· ∈ Y) (aux_decl_444 c₀ i * aux_decl_444 c j - aux_decl_444 c₀ j * aux_decl_444 c i) (B _) (n.trans (P.aux_le_lem_2368 _ R)) (aux_lem_31347 y (P.aux_le_lem_2368 _ R))
      ((((g₀.hom i).mul (g.hom j)).sub ((g₀.hom j).mul (g.hom i))).totalDegree_le.trans ((aux_le_lem_3231 (B 6) _).trans_eq (aux_eq_lem_9196 1 6 R)))
      (fun x m s => ?_) x m
    · rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
      exact this
    rw [aux_eq_lem_9196] at s
    obtain ⟨o, e⟩ := nz g₀ x m
    have u := fun i => h ⟨(x, _, i, o), aux_lem_30636 s (aux_le_lem_6523 (by omega) R), val x m s i o e, div_mul_cancel₀ _ e⟩
    have u1 := u i
    have aux_sym_8753 := u j
    simp only [AuxNs283] at u1 aux_sym_8753 e
    rw [map_sub, map_mul, map_mul, ← u1, ← aux_sym_8753]
    ring
  obtain ⟨o, e⟩ := nz g₀ x m
  obtain ⟨o', e'⟩ := nz g x m
  refine ⟨AuxNs283 (aux_decl_444 c) x o / AuxNs283 (aux_decl_444 c₀) x o, div_ne_zero (fun q => mul_ne_zero e e' ((aux_sym_6281 o o').trans (by rw [q, mul_zero]))) e, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff e, mul_comm, aux_sym_6281, mul_comm]

end aux_sym_4729.AuxNs6332.aux_sym_10287
