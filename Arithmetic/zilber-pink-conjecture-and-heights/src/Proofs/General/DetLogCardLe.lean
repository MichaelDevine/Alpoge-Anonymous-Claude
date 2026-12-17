import Proofs.IntermediateField.IntermediateFieldPolyMatrix38
import Proofs.Padic.PadicPolyMatrix6
import Proofs.IntermediateField.IntermediateFieldNumberFieldPadic2
import Proofs.Matrix.MatrixDetFinrank17

set_option autoImplicit false
namespace aux_sym_4729.AuxNs619
open aux_sym_6671 AuxNs4961 aux_sym_4958 aux_sym_3199
open aux_sym_9078 (aux_sym_6975)
variable {R R' j k : ℕ} {P : ℕ → Prop}

theorem aux_sym_9563.up (h : aux_sym_9563 j R P) (e : j ≤ k := by decide) : aux_sym_3759 (A k R) P := h.imp fun _ h => ⟨AuxNs4961.up h.1 e, h.2⟩
theorem aux_sym_3759.le (h : aux_sym_3759 R P) (e : R ≤ R') : aux_sym_3759 R' P := h.imp fun _ h => ⟨h.1.trans e, h.2⟩
theorem aux_le_lem_302 {F : ℕ → ℕ} (g : AuxStruct114 F) (k R : ℕ) : A (9 * k) R ≤ F^[k] R := by
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [Function.iterate_succ_apply', mul_add, add_comm, ← aux_eq_lem_6854]
    exact (g.le _).trans (g.mono i)
theorem aux_eq_lem_5116 (g : ℕ) : Fintype.card (aux_sym_6975 g) = g + g := by simp
theorem aux_sym_2257 {S : aux_sym_10109} (f : aux_sym_4940 S) (sg : auxDef_2420) (B : aux_sym_6058 R) {D : AuxStruct54} {g : ℕ} (n : D.n ≤ R) (d : (aux_sym_9261 D.L ℤ).det.natAbs ≤ R)
    (h : g ≤ R) : aux_sym_9563 60 R (auxDef_4318 S D g) := by
  obtain ⟨a2, l1, aux_sym_1247, -, -, -, -, -, -, aux_sym_7098, -, -, a3, aux_sym_3338, c2, f1⟩ := f.aux_sym_4870
  obtain ⟨aux_sym_10256, aux_sym_5655, aux_sym_5923, -, aux_sym_8463, aux_sym_8421, aux_sym_4870, -⟩ := f.xs
  have aux_sym_6612 := AuxNs6908.aux_lem_13155 l1
  have r1 := AuxNs6908.aux_lem_21419 l1 aux_sym_10256
  have i : Fintype.card (aux_sym_6975 g) ≤ A 1 R := (aux_eq_lem_5116 g).trans_le (AuxNs4961.ad B (AuxNs4961.aux_sym_151 h) (AuxNs4961.aux_sym_151 h))
  have G : 4 * Fintype.card (aux_sym_6975 g) ≤ A 2 R := AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_2745 B (by decide)) i
  have z := sg _ _ (AuxNs4961.aux_sym_7269 B) G
  rw [aux_eq_lem_6854] at z
  have B' := AuxNs4961.aux_sym_7269 (j := 9 + 2) B
  have := of_card_lem_24 (AuxNs4961.aux_sym_7269 (j := 20) B') l1 aux_sym_4870 r1 (AuxNs6908.aux_lem_30889 (AuxNs6908.aux_sym_2050 l1)) rfl (AuxNs4961.aux_sym_151 (AuxNs4961.up G))
    (AuxStruct292.of_card_lem_103 B' l1 aux_sym_5655 aux_sym_6612 r1 D (AuxNs4961.up i)).up (aux_sym_2197.aux_lem_30177 B' a2 l1 aux_sym_10256 aux_sym_5655 aux_sym_6612 r1 D z.io (AuxNs4961.aux_sym_151 n) (AuxNs4961.aux_sym_151 d))
    (aux_lem_8195 B' l1 aux_sym_6612 r1 (AuxNs6908.aux_sym_2050 l1) D z.io).up (AuxNs2759.aux_lem_13998 B' r1 (aux_sym_7296.aux_sym_4978 aux_sym_2206.AuxNs998.aux_decl_456) aux_lem_1152 D z.io).up
    (AuxNs2526.aux_lem_12520 B' a3 aux_sym_8421 aux_sym_5923 aux_sym_8463 r1 S D z).up (aux_lem_21690 B' l1 aux_sym_1247 aux_sym_7098 z) (aux_lem_12410 B' l1 aux_sym_1247 aux_sym_3338 c2 f1 z).up
  exact this.imp fun _ h => ⟨AuxNs4961.up (h.1.trans_eq (aux_eq_lem_6854.trans aux_eq_lem_6854)), h.2⟩
theorem aux_sym_4680 {S : aux_sym_10109} (f : aux_sym_4940 S) (sg : auxDef_2420) (B : aux_sym_6058 R) {g : ℕ} (h : g ≤ R) : aux_sym_9563 45 R (auxDef_12930 g) := by
  obtain ⟨-, l1, aux_sym_1247, aux_sym_3490, aux_sym_10256, aux_sym_5791, aux_sym_5655, aux_sym_9088, aux_sym_6849, -, -, a1, -, aux_sym_3338, c2, f1⟩ := f.aux_sym_4870
  have G : aux_sym_11009 g ≤ A 3 R := by
    rw [aux_sym_11009, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, aux_eq_lem_5116]
    exact AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_151 h) (AuxNs4961.aux_sym_255 B (AuxNs4961.ad B (AuxNs4961.aux_sym_151 h) (AuxNs4961.aux_sym_151 h)) (AuxNs4961.aux_sym_2745 B (by simp)))
  exact (aux_lem_15203 (AuxNs4961.aux_sym_7269 (AuxNs4961.aux_sym_7269 B)) l1 aux_sym_1247 aux_sym_3490 aux_sym_10256 aux_sym_5791 aux_sym_5655 aux_sym_9088 aux_sym_6849 a1 aux_sym_3338 c2 f1 (sg _ _ (AuxNs4961.aux_sym_7269 B) (AuxNs4961.aux_sym_151 h)) (sg _ _ (AuxNs4961.aux_sym_7269 B) G)).imp
    fun _ h => ⟨AuxNs4961.up (h.1.trans_eq (aux_eq_lem_6854.trans aux_eq_lem_6854)), h.2⟩

theorem aux_lem_29536 (kf : K.auxDef_9620) (aux_sym_8261 : complexDef_350) (sg : auxDef_2420) {F : ℕ → ℕ} {S : aux_sym_10109} (f : aux_sym_4940 S) (aux_sym_8744 : AuxStruct114 F) (lc : aux_sym_7725.AuxNs488 F) :
    auxDef_9371 S F^[98] := fun D U₀ R B i e => by
  obtain ⟨a2, l1, aux_sym_1247, -, -, -, -, -, -, -, base, a1, -, aux_sym_3338, c2, f1⟩ := f.aux_sym_4870
  obtain ⟨aux_sym_10256, aux_sym_5655, -, t1, aux_sym_8463, -, -, aux_sym_5907, gen⟩ := f.xs
  obtain ⟨aux_sym_3308, ne, aux_sym_4826, aux_sym_1457, h_step_21356, aux_sym_7536, log, h_step_52353, aux_sym_3817, mk, x⟩ := f.e
  have n := i.sz.1
  have d := aux_sym_5284 B i.sz
  obtain ⟨aux_sym_10075, t, tor⟩ := aux_sym_1065.aux_lem_17342 B aux_sym_3308 ne aux_sym_4826 aux_sym_1457 h_step_21356 aux_sym_7536 x kf aux_sym_8261 a2 log h_step_52353 aux_sym_3817 mk aux_lem_10590 aux_lem_1152 (AuxNs176.aux_sym_39 a2) aux_sym_5907 gen i e
  obtain ⟨aux_sym_9789, e₀, aux_sym_4847⟩ := e.1
  obtain ⟨c₀, c₁, aux_sym_6786⟩ : aux_sym_9563 5 R (auxDef_9656 D) := ⟨_, AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_3081 B (AuxNs4961.aux_sym_151 n)) (AuxNs4961.ad B (AuxNs4961.aux_sym_2745 B (by decide)) (AuxNs4961.aux_sym_9569 B (AuxNs4961.aux_sym_151 n) (AuxNs4961.aux_sym_2745 B (by decide)))),
    fun y m => let ⟨_, h⟩ := AuxNs176.aux_sym_39 a2 D; ⟨(h y m).1, (h y m).2.1, AuxNs176.aux_lem_32626 a2 D y m, (h y m).2.2.2⟩⟩
  have re := (aux_lem_24505 W.aux_sym_4088 a2 aux_sym_10256 aux_sym_5655 D).2
  have r : 4 * ((D.n + 1) ^ D.n * 2) ≤ A 40 R :=
    AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_2745 B (by decide)) (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_9569 B (AuxNs4961.ad B (AuxNs4961.aux_sym_151 n) (AuxNs4961.aux_sym_2745 B (by decide))) (AuxNs4961.aux_sym_151 n)) (AuxNs4961.aux_sym_2745 B (by decide)))
  have B₁ := AuxNs4961.aux_sym_7269 (j := 60) (AuxNs4961.aux_sym_7269 (j := 40) B)
  have u : ∀ {a}, a ≤ A 40 R → a ≤ A 45 (A 60 (A 40 R)) := fun h => AuxNs4961.aux_sym_151 (AuxNs4961.aux_sym_151 h)
  have v : ∀ {a}, a ≤ A 45 (A 60 (A 40 R)) → a ≤ F (A 45 (A 60 (A 40 R))) := fun h => (AuxNs4961.aux_sym_151 h).trans (aux_sym_8744.le _)
  have B₀ : aux_sym_6058 _ := v (AuxNs4961.aux_sym_7269 B₁)
  obtain ⟨aux_sym_10311, a₀, aux_sym_1303⟩ := Ab.of_det_lem_8 B₀ l1 aux_sym_1247 base a1 aux_sym_3338 c2 f1 aux_sym_10256 aux_sym_5655 t1 aux_lem_1152 aux_sym_8463 gen aux_sym_6786 re aux_sym_4847 tor (aux_sym_789.aux_lem_33269 aux_lem_1152 gen tor)
    (fun g h => aux_sym_2257 f sg (AuxNs4961.aux_sym_7269 B) (AuxNs4961.aux_sym_151 n) (AuxNs4961.up d) (h.trans r)) (fun g h => aux_sym_3759.le (aux_sym_4680 f sg B₁ h) (v le_rfl))
    (fun g h => lc D.n D.L (aux_sym_6975 g) c₀ _ (AuxNs4961.aux_sym_7269 B₁) (u (AuxNs4961.aux_sym_151 n)) (fun a b c => by
      rw [Int.abs_eq_natAbs]; exact_mod_cast u (AuxNs4961.aux_sym_151 (i.sz.2 a b c))) ((aux_eq_lem_5116 g).trans_le (AuxNs4961.ad B₁ (AuxNs4961.aux_sym_151 h) (AuxNs4961.aux_sym_151 h))) (u (AuxNs4961.up c₁))
      ⟨_, D.mem⟩) (v (AuxNs4961.aux_sym_151 le_rfl)) (v (u (AuxNs4961.aux_sym_151 e₀))) (v (u t)) (v (u t)) (v (u (AuxNs4961.up d)))
  refine ⟨_, le_trans (b := A (9 * 4) (F (A 45 (A 60 (A 40 R))))) ?_ ?_, aux_lem_26133 aux_sym_6786 aux_sym_4847 (aux_lem_25689 aux_lem_1152 aux_sym_6786 tor) aux_sym_1303⟩
  · have n := v (u (AuxNs4961.aux_sym_151 n))
    have c := v (u (AuxNs4961.up c₁))
    exact AuxNs4961.ad (j := 35) B₀ (AuxNs4961.ad B₀ (AuxNs4961.ad B₀ (AuxNs4961.aux_sym_255 B₀ (AuxNs4961.aux_sym_2745 B₀ (by decide)) (AuxNs4961.aux_sym_255 B₀ (AuxNs4961.aux_sym_255 B₀ (AuxNs4961.aux_sym_3081 B₀ (AuxNs4961.aux_sym_151 n)) (AuxNs4961.aux_sym_9569 B₀ (AuxNs4961.ad B₀ (AuxNs4961.aux_sym_255 B₀ (AuxNs4961.aux_sym_9569 B₀ (AuxNs4961.aux_sym_151 c)
      (AuxNs4961.aux_sym_2745 B₀ (by decide))) (AuxNs4961.aux_sym_151 n)) (AuxNs4961.aux_sym_2745 B₀ (by decide))) (AuxNs4961.aux_sym_151 n))) (AuxNs4961.aux_sym_151 (v (u (AuxNs4961.up d)))))) (AuxNs4961.aux_sym_255 B₀ (AuxNs4961.aux_sym_2745 B₀ (by decide))
        (AuxNs4961.aux_sym_151 (v (u t))))) (AuxNs4961.aux_sym_151 (v (u (AuxNs4961.aux_sym_151 e₀))))) (AuxNs4961.up a₀)
  · rw [aux_eq_lem_6854, aux_eq_lem_6854]
    refine (aux_le_lem_302 aux_sym_8744 4 _).trans ((aux_sym_8744.mono.iterate 4 (aux_sym_8744.mono ((aux_le_lem_8047 (by decide)).trans (aux_le_lem_302 aux_sym_8744 93 R)))).trans_eq ?_)
    rw [← Function.iterate_succ_apply, ← Function.iterate_add_apply]
end aux_sym_4729.AuxNs619
