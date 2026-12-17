module

public import Proofs.Topology.FilterFinsetCard6
public import Proofs.Topology.FilterFinsetCard5
public import Proofs.Finset.ExpFinset2

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace AuxNs787

noncomputable def aux_decl_269 (T : (∀ v, Y v) → ℚ) : ℝ := ∑ y, |(T y : ℝ)|

theorem aux_le_lem_2975 (T : (∀ v, Y v) → ℚ) : 0 ≤ aux_decl_269 T :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem aux_le_lem_10656 (T : (∀ v, Y v) → ℚ) (y : ∀ v, Y v) : |(T y : ℝ)| ≤ aux_decl_269 T :=
  single_le_sum (f := fun y => |(T y : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ y)

theorem aux_eq_lem_4828 (n : ℕ) (T : (∀ v, Y v) → ℚ) : aux_decl_269 (aux_sym_9569 n T) = aux_decl_269 T ^ n := by
  simp only [aux_decl_269, aux_sym_9569, Rat.cast_prod, abs_prod, Fintype.sum_pow]
  exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ => rfl

theorem exp_le_lem_354 (n : ℕ) (T : (∀ v, Y v) → ℚ) : aux_decl_269 (aux_sym_9569 n T) ≤ Real.exp (aux_decl_269 T * n) :=
  (aux_eq_lem_4828 n T).le.trans (exp_le_lem_70 (aux_le_lem_2975 T) n)

theorem card_eq_lem_14 (X : V → Type) [∀ v, Fintype (X v)] (n : ℕ) :
    Fintype.card (∀ v, Fin n → X v) = Fintype.card (∀ v, X v) ^ n := by
  simp [Fintype.card_pi, prod_pow]

def aux_sym_97 (l m : ℕ) (A : Type) : (Fin l → Fin m → A) ≃ (Fin (l * m) → A) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl A))

theorem aux_eq_lem_13426 (l m : ℕ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, Fin l → Fin m → Y v) :
    aux_sym_9569 l (aux_sym_9569 m T) z = aux_sym_9569 (l * m) T fun v => aux_sym_97 l m _ (z v) := by
  simp only [aux_sym_9569]
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp [aux_sym_97]

theorem aux_lem_32818 (l m r : ℕ) (S : (∀ v, X v) → ℚ) :
    ∃ (g₀ : ∀ v, (Fin (l * m + r) → X v) → Fin r → X v)
      (g₁ : ∀ v, (Fin (l * m + r) → X v) → Fin l → Fin m → X v),
      ∀ x, aux_sym_9569 (l * m + r) S x =
        aux_sym_9569 r S (fun v => g₀ v (x v)) * aux_sym_9569 l (aux_sym_9569 m S) fun v => g₁ v (x v) := by
  refine ⟨fun _ x i => x (Fin.natAdd (l * m) i),
    fun _ x i j => x (Fin.castAdd r (finProdFinEquiv (i, j))), fun x => ?_⟩
  simp only [aux_sym_9569, Fin.prod_univ_add]
  refine (mul_comm _ _).trans (congrArg (_ * ·) ?_)
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]

theorem aux_lem_1775 (n : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ)
    (z : ∀ v, Fin n → X v × Y v) :
    aux_sym_9569 n (aux_sym_6806 S T) z =
      aux_sym_6806 (aux_sym_9569 n S) (aux_sym_9569 n T) fun v => Equiv.arrowProdEquivProdArrow _ _ _ (z v) := by
  simp [aux_sym_9569, aux_sym_6806, prod_mul_distrib, Equiv.arrowProdEquivProdArrow]

theorem finset_eq_lem_104 {A : Type} [DecidableEq A] (n : ℕ) :
    aux_sym_9569 n (finset_aux (A := A) (univ : Finset V)) = finset_aux (A := Fin n → A) univ := by
  funext z
  simp only [aux_sym_9569, finset_aux, mem_univ, forall_const, prod_ite_zero, prod_const_one, funext_iff]
  exact if_congr ⟨fun h u v i => h i u v, fun h i u v => h u v i⟩ rfl rfl

end AuxNs787

open AuxNs787

variable {O : AuxNs5159} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {U : (∀ v, Z v) → ℚ}

theorem AuxNs1756.mono {θ acc acc' : ℝ} {J : ℕ} (h : AuxNs1756 θ acc J S T)
    (ha : acc ≤ acc') :
    AuxNs1756 θ acc' J S T :=
  h.imp fun _ ⟨e, W, hx⟩ => ⟨e, W, fun x => (hx x).trans ha⟩

theorem AuxNs3436.aux_lem_14633 (hT : Integral T)
    (h : ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ,
      AuxNs1291 θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (Real.exp (η * n)))
        (aux_sym_9569 n S) (aux_sym_9569 n T)) :
    AuxNs3436 O S T := by
  intro η hη
  set η' := η / (2 * Fintype.card V + 3) with aux_sym_600
  have h0 : 0 < η' := by positivity
  obtain ⟨n₀, hn₀, hh⟩ :=
    (AuxNs5159.AuxNs5983.aux_sym_3286 (h η' h0) one_le_two).aux_decl_400 (O.aux_le_lem_8955 ((9 + 4 / η' ^ 2) / η'))
  refine ⟨n₀, hn₀, fun C hC n hn θ => ?_⟩
  obtain ⟨⟨h2C, hA⟩, hl⟩ := hh C hC n hn
  obtain ⟨a, ha, hd⟩ := aux_lem_16472 h0 hC (by linarith) hl
  obtain ⟨J, aux_sym_5952, hap⟩ := (hA θ).card_le_lem_94 (hT.aux_sym_9569 n) a
  refine ⟨J, aux_sym_5952.trans ?_, hap.mono ?_⟩
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.cast_nonneg ha _)
      (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, aux_sym_600]
    congr 1
    field_simp
    push_cast
    ring
  · simp only [neg_mul]
    linarith [exp_le_lem_150 (a := 2 * C * n) (b := C * n) (by nlinarith) le_rfl]

theorem AuxNs3436.of_exp_lem_14 (hT : Integral T) (r : ℝ)
    (h : ∀ η : ℝ, 0 < η → O.AuxNs5983 fun C n => ∀ θ : ℝ,
      AuxNs1291 θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (aux_sym_9569 n S) (aux_sym_9569 n T)) :
    AuxNs3436 O S T :=
  AuxNs3436.aux_lem_14633 hT fun η hη =>
    ((h η hη).aux_decl_400 (AuxNs5159.aux_le_lem_8955 O (2 * r / η ^ 2))).mono fun _ _ _ hn θ =>
      (hn.1 θ).mono le_rfl le_rfl (Real.exp_le_exp.2 (exp_le_lem_256 hη hn.2))

theorem AuxNs3436.approx (h : AuxNs3436 O S T) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ,
    n₀ C ≤ n → ∀ θ : ℝ,
      AuxNs1291 θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (aux_sym_9569 n S) (aux_sym_9569 n T) := by
  exact ⟨aux_decl_269 T, aux_le_lem_2975 T, fun η hη => AuxNs5159.AuxNs5983.mono (h η hη) fun _ _ n hn θ =>
    let ⟨_, aux_sym_5952, hA⟩ := hn θ
    (hA.aux_lem_14262 (Real.one_le_exp (mul_nonneg (aux_le_lem_2975 T) n.cast_nonneg))
      (exp_le_lem_354 n T)).mono le_rfl aux_sym_5952 le_rfl⟩

end aux_sym_4249
