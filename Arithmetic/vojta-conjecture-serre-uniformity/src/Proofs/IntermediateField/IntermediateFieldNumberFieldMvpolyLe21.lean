import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace12
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationLe12

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
open NumberField Height MvPolynomial Module aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field
open aux_sym_5167.V.aux_sym_7037.aux_sym_8946.AuxNs6893
open Fintype (card)

namespace AuxNs5156

theorem le_of_number_field_lem_105 (hT : numberFieldFinrankLogDef_28) {G G' : ℕ → ℕ} (h_step_35702 : Lift G G') (F : Type) [Field F]
    [NumberField F] (g : ℕ) : 1 + auxDef_26 (G (G (G (G g)))) F ≤ auxDef_26 (G' g) F := by
  obtain ⟨-, hmono, aux_sym_1561, -, hmul⟩ := hT F
  have hG : aux_sym_8606 G := h_step_35702.1
  have hb : 1 ≤ G (G (G (G g))) := le_trans (by omega) (aux_le_lem_8671 hG (G (G (G g))))
  have h1 : (1 : ℝ) ≤ auxDef_26 (G (G (G (G g)))) F :=
    le_trans (by exact_mod_cast hb) (aux_sym_1561 _)
  have h2 : ((2 : ℕ) : ℝ) * auxDef_26 (G (G (G (G g)))) F ≤ auxDef_26 (2 * G (G (G (G g)))) F := hmul _ 2
  have h3 : 2 * G (G (G (G g))) ≤ G' g :=
    (aux_le_lem_8078 hG _).trans (aux_le_lem_7166 h_step_35702 (by norm_num : 5 ≤ 99) g)
  have h4 := hmono _ _ h3
  push_cast at h2
  linarith

end AuxNs5156

open AuxNs5156 in
theorem aux_lem_8044 : AuxNs5156 := by
  intro h_step_28764 G G' h_step_35702 hL hR hF g P T B _ u h_step_55255 h_step_13557 hB hu aux_sym_5952
  classical
  obtain ⟨h_step_22263, h_step_27887, -, -, -, -, h_step_49297, h_step_3627, -⟩ := hL
  have hG : aux_sym_8606 G := h_step_35702.1
  let E : AuxNs1828 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_step_55255.2.1 }
  have hx : ∀ b, aux_sym_9536 g E.y (P.x b) := h_step_55255.2.2.1
  have hT : Function.Injective T := h_step_55255.2.1.injective.of_comp
  have hn : P.n ≤ g + 1 := by
    have h1 := Fintype.card_le_of_injective T hT
    have h2 := h_step_55255.1
    simp only [Fintype.card_fin] at h1
    omega
  have hM : P.M ≤ g := by have := h_step_55255.1; omega
  have hg2 : g + 2 ≤ G g := aux_le_lem_8671 hG g
  have h_step_28395 : G g + 2 ≤ G (G g) := aux_le_lem_8671 hG (G g)
  have h_step_25071 : G (G g) + 2 ≤ G (G (G g)) := aux_le_lem_8671 hG (G (G g))
  have h_step_20240 : G (G (G g)) + 2 ≤ G (G (G (G g))) := aux_le_lem_8671 hG (G (G (G g)))
  have h_step_35209 : ∀ β i, aux_sym_9536 (G g) E.y (u β i) := fun β i =>
    (h_step_27887 E g (Fin (P.M + 1))).1 P.x (u β i) hx (hu β i)
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 =>
    aux_sym_5952 β (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  choose Q hQb h_step_17208 h_step_8187 using fun p : B × Fin P.n => h_step_49297 E (G g) (u p.1 p.2) (h_step_35209 p.1 p.2)
  let ξ : Fin P.n ⊕ B × Fin P.n → P.K := Sum.elim (fun t => P.x (T t)) fun p => u p.1 p.2
  have h_step_50772 : ∀ p, ξ ∘ aux_sym_268 p = fun o : Option (Fin P.n) => o.elim (u p.1 p.2) E.y := fun p => by
    funext o
    cases o <;> rfl
  let ρ : B × Fin P.n → MvPolynomial (Fin P.n ⊕ B × Fin P.n) ℤ := fun p => rename (aux_sym_268 p) (Q p)
  have hρ : ∀ p, aeval ξ (ρ p) = 0 := fun p => by
    simp only [ρ, aeval_rename, h_step_50772]
    exact h_step_17208 p
  have hN : card (Fin P.n ⊕ B × Fin P.n) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    calc P.n + card B * P.n = P.n * (1 + card B) := by ring
      _ ≤ G g := aux_le_lem_802 hG (by omega) (by omega)
  have hN' : card B * P.n ≤ G g := by
    have h := hN
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    omega
  have h_step_7438 : ∀ l, aux_sym_9536 (G g) E.y (ξ l) := by
    rintro (t | p)
    · exact aux_sym_10705 (aux_sym_5016 hG g) (hx (T t))
    · exact h_step_35209 p.1 p.2
  obtain ⟨h_step_46772, h_step_36191, h_step_43670⟩ := hR E (G g) (Fin (P.M + 1)) P.x (Finset.univ.image ξ)
    ⟨show card (Fin P.n) ≤ G g by simp only [Fintype.card_fin]; omega, show card (Fin (P.M + 1)) ≤ G g by simp only [Fintype.card_fin]; omega,
      fun l => aux_sym_10705 (aux_sym_5016 hG g) (hx l)⟩
    ⟨Finset.card_image_le.trans (by simpa using hN), fun f hf => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hf
      exact h_step_7438 l⟩
    (fun f _ => by
      rw [show gen P.x = ⊤ from P.intermediate_field_fld_3]
      exact IntermediateField.mem_top)

  have aux_sym_7299 : ∀ {k : ℕ} {f : P.K}, k ≤ 99 → aux_sym_9536 (G^[k] g) E.y f → aux_sym_9536 (G' g) E.y f :=
    fun hk hf => aux_sym_10705 (aux_le_lem_7166 h_step_35702 hk g) hf
  have hInv : ∀ {k : ℕ} {f : P.K}, aux_sym_9536 k E.y f → aux_sym_9536 (G k) E.y f⁻¹ :=
    fun hf => (h_step_22263 E _ _ _ hf hf).2.2.2.1
  have h_step_10585 : ∀ s (p : B × Fin P.n), aux_sym_9536 (G (G (G g))) E.y (P.aux_sym_1508 s (u p.1 p.2)) := by
    intro s p
    have hc : ∀ m : ℤ, m.natAbs ≤ 1 → aux_sym_9536 (G (G g)) E.y (m : P.K) := fun m hm =>
      (h_step_22263 E _ _ _ (h_step_35209 p.1 p.2) (h_step_35209 p.1 p.2)).2.2.2.2.2 m (hm.trans (Nat.one_le_two_pow))
    refine h_step_3627 E (G (G g)) (P.aux_sym_1508 s) (u p.1 p.2) ⟨show card (Fin P.n) ≤ G (G g) by
      simp only [Fintype.card_fin]; omega, show card (Fin P.n) ≤ G (G g) by simp only [Fintype.card_fin]; omega,
      fun l => ?_⟩ (aux_sym_10705 (aux_sym_5016 hG _) (h_step_35209 p.1 p.2))
    show aux_sym_9536 (G (G g)) E.y (P.aux_sym_1508 s (P.x (T l)))
    rw [h_step_13557 l s]
    split_ifs
    · simpa using hc 1 (by norm_num)
    · simpa using hc 0 (by norm_num)
  have h_step_42791 : ∀ β, aux_sym_9536 (G^[6] g) E.y (P.aux_sym_10671 (u β))⁻¹ := by
    intro β
    have h_step_1308 : ∀ i j, aux_sym_9536 (G (G (G (G g)))) E.y (P.aux_sym_1508 j (u β i) / u β i) := fun i j => by
      rw [div_eq_mul_inv]
      exact (h_step_22263 E _ _ _ (h_step_10585 j (β, i))
        (aux_sym_10705 (aux_sym_5016 hG _) (hInv (h_step_35209 β i)))).2.1
    have aux_sym_6395 := (h_step_27887 E (G (G (G (G g)))) (Fin P.n)).2 (Matrix.of fun i j => P.aux_sym_1508 j (u β i) / u β i)
      (by simp only [Fintype.card_fin]; omega) h_step_1308
    exact hInv aux_sym_6395
  have h_step_22712 : ∀ p : B × Fin P.n, aux_sym_9536 (G^[5] g) E.y (aeval (ξ ∘ aux_sym_268 p) (pderiv none (Q p)))⁻¹ := by
    intro p
    refine hInv ((h_step_27887 E (G (G (G g))) (Option (Fin P.n))).1 (ξ ∘ aux_sym_268 p) _ (fun o => ?_)
      ⟨pderiv none (Q p), 1, aux_sym_6714 (aux_le_lem_8078 hG _) (mvpoly_lem_307 (hQb p) none),
        aux_sym_413 _, by simp, by simp⟩)
    rw [h_step_50772]
    cases o with
    | none => exact aux_sym_10705 ((aux_sym_5016 hG _).trans (aux_sym_5016 hG _)) (h_step_35209 p.1 p.2)
    | some t => exact aux_sym_10705 (aux_le_lem_5421 hG (Nat.zero_le 3) le_rfl) (hx (T t))
  let aux_sym_2639 := Finset.univ.image fun p : B × Fin P.n => (u p.1 p.2)⁻¹
  let aux_sym_6929 := Finset.univ.image fun q : Fin P.n × (B × Fin P.n) => P.aux_sym_1508 q.1 (u q.2.1 q.2.2)
  let aux_sym_3065 := Finset.univ.image fun β => (P.aux_sym_10671 (u β))⁻¹
  let E6 := Finset.univ.image fun p : B × Fin P.n => (aeval (ξ ∘ aux_sym_268 p) (pderiv none (Q p)))⁻¹
  refine ⟨h_step_46772 ∪ Finset.univ.image ξ ∪ aux_sym_2639 ∪ aux_sym_6929 ∪ aux_sym_3065 ∪ E6, ⟨?_, ?_⟩, ?_⟩
  · have c1 := h_step_36191.1
    have c2 : (Finset.univ.image ξ).card ≤ G g := Finset.card_image_le.trans (by simpa using hN)
    have aux_sym_10146 : aux_sym_2639.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have aux_sym_10046 : aux_sym_6929.card ≤ G (G g) := Finset.card_image_le.trans (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      exact aux_le_lem_802 hG (by omega) (by omega))
    have aux_sym_4544 : aux_sym_3065.card ≤ g := Finset.card_image_le.trans (by simpa using hB)
    have aux_sym_6327 : E6.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have hsum : (h_step_46772 ∪ Finset.univ.image ξ ∪ aux_sym_2639 ∪ aux_sym_6929 ∪ aux_sym_3065 ∪ E6).card ≤
        h_step_46772.card + (Finset.univ.image ξ).card + aux_sym_2639.card + aux_sym_6929.card + aux_sym_3065.card + E6.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact Finset.card_union_le _ _
    have aux_sym_10106 : 6 * G (G g) ≤ G (G (G g)) := aux_le_lem_802 hG (by omega) (by omega)
    have hfin : G (G (G g)) ≤ G' g := aux_le_lem_7166 h_step_35702 (by norm_num : 3 ≤ 99) g
    omega
  · intro f hf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, aux_sym_2639, aux_sym_6929, aux_sym_3065, E6] at hf
    rcases hf with ((((hf | ⟨l, rfl⟩) | ⟨p, rfl⟩) | ⟨q, rfl⟩) | ⟨β, rfl⟩) | ⟨p, rfl⟩
    · exact aux_sym_7299 (k := 2) (by norm_num) (h_step_36191.2 f hf)
    · exact aux_sym_7299 (k := 1) (by norm_num) (h_step_7438 l)
    · exact aux_sym_7299 (k := 2) (by norm_num) (hInv (h_step_35209 p.1 p.2))
    · exact aux_sym_7299 (k := 3) (by norm_num) (h_step_10585 q.1 q.2)
    · exact aux_sym_7299 (by norm_num) (h_step_42791 β)
    · exact aux_sym_7299 (by norm_num) (h_step_22712 p)

  intro F _ _ z hz
  have hmem : ∀ f, (f ∈ h_step_46772 ∨ f ∈ Finset.univ.image ξ ∨ f ∈ aux_sym_2639 ∨ f ∈ aux_sym_6929 ∨ f ∈ aux_sym_3065 ∨ f ∈ E6) → f ∈ z.A := by
    intro f hf
    apply hz
    simp only [Finset.mem_union]
    tauto
  have h_step_50307 : ∀ l, ξ l ∈ z.A := fun l =>
    hmem _ (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have h_step_55331 : ∀ p : B × Fin P.n, (u p.1 p.2)⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))
  have h_step_54880 : ∀ s l, P.aux_sym_1508 s (ξ l) ∈ z.A := by
    rintro s (t | p)
    · show P.aux_sym_1508 s (P.x (T t)) ∈ z.A
      rw [h_step_13557 t s]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact hmem _ (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (s, p)))))))
  have h_step_14430 : ∀ β, (P.aux_sym_10671 (u β))⁻¹ ∈ z.A := fun β =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
  have h_step_31429 : ∀ p, (aeval (ξ ∘ aux_sym_268 p) (pderiv none (Q p)))⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))))
  have h_step_40344 : ∀ p, z.val (aeval (ξ ∘ aux_sym_268 p) (pderiv none (Q p))) ≠ 0 := fun p =>
    (aux_sym_63 z (aux_sym_10227 z (ξ ∘ aux_sym_268 p) (fun o => h_step_50307 _) _).1 (h_step_31429 p) (by rw [h_step_50772]; exact h_step_8187 p)).1
  have htan := of_derivation_mvpoly_lem_3 (fun s => P.aux_sym_1508 s) ξ ρ hρ (fun s t => h_step_13557 t s) z h_step_50307 h_step_54880
    (aux_sym_2085 ξ Q z h_step_50307 h_step_40344)
  have aux_sym_7917 : ∀ p, aux_sym_388 (G (G (G g))) (ρ p) := fun p =>
    aux_sym_10023 (aux_injective_lem_351 p) (aux_sym_6714 (aux_sym_5016 hG _) (hQb p))
  rcases hF (G (G (G g))) (Fin P.n) (B × Fin P.n) ρ (by omega) aux_sym_7917 F _ _ htan with hex | hineq
  · exact Or.inl (aux_lem_7501 (aux_le_lem_7166 h_step_35702 (by norm_num : 4 ≤ 99) g) hex)
  right
  intro a b
  let I : B → Fin P.n → Fin P.n ⊕ B × Fin P.n := fun β t => Sum.inr (β, t)
  have hfr : ∀ β, (P.aux_sym_10671 (u β)) ∈ z.A ∧ matrixDetDef_2 (fun l => z.val (ξ l))
      (fun s l => z.val (P.aux_sym_1508 s (ξ l))) (I β) = z.val (P.aux_sym_10671 (u β)) := fun β =>
    aux_lem_12252 (fun s => P.aux_sym_1508 s) ξ z (I β) (fun t => hu0 β t) (fun t => h_step_50307 _) (fun t => h_step_55331 (β, t))
      (fun s t => h_step_54880 s _)
  have aux_sym_8036 : ∀ β, matrixDetDef_2 (fun l => z.val (ξ l)) (fun s l => z.val (P.aux_sym_1508 s (ξ l))) (I β) ≠ 0 := fun β => by
    rw [(hfr β).2]
    exact (aux_sym_63 z (hfr β).1 (h_step_14430 β) (aux_sym_5952 β)).1
  have key := hineq (I ∘ a) (I ∘ b) (fun w => aux_sym_8036 (a w)) (fun w => aux_sym_8036 (b w))
  have heq : aux_sym_5267 (fun β => z.val (P.aux_sym_10671 (u β))) (fun β i => z.val (u β i)) a b =
      aux_sym_5267 (matrixDetDef_2 (fun l => z.val (ξ l)) (fun s l => z.val (P.aux_sym_1508 s (ξ l))))
        (fun J s => z.val (ξ (J s))) (I ∘ a) (I ∘ b) := by
    have : (fun β => z.val (P.aux_sym_10671 (u β))) =
        fun β => matrixDetDef_2 (fun l => z.val (ξ l)) (fun s l => z.val (P.aux_sym_1508 s (ξ l))) (I β) :=
      funext fun β => ((hfr β).2).symm
    rw [this]
    rfl
  rw [heq]
  refine key.trans ?_
  have hc : (g + 1) * card (Fin P.n ⊕ B × Fin P.n) * G (G g) * (P.M + 1) ≤ G (G (G g)) + 1 :=
    (aux_le_lem_1198 hG (by omega) (by omega) le_rfl (by omega)).trans (Nat.le_succ _)
  have hhx := sum_le_lem_283 (fun l => z.val (ξ l)) (fun i => z.val (P.x i))
    (by simp only [P.x_zero, aux_lem_319]) (G (G g)) g (G (G (G g)))
    (fun l => h_step_43670 F z (fun f hf => hmem f (Or.inl hf)) (ξ l) (Finset.mem_image_of_mem _ (Finset.mem_univ l))) hc
  have h_step_7003 := le_of_number_field_lem_105 h_step_28764 h_step_35702 F g
  have aux_sym_6653 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hdt := mul_le_mul_of_nonneg_left h_step_7003 aux_sym_6653
  rw [mul_add, mul_one] at hdt
  linarith

end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
