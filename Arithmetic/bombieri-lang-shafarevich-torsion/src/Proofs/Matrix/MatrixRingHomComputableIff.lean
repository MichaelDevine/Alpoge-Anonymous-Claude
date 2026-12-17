import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Norm.RingHomPrimeNorm2
import Proofs.NumberField.NumberFieldValuationPadicEq
import Proofs.MvPolynomial.MvpolyRingHomComplexMem
import Proofs.Polynomial.PolyMatrixRingHom4
import Proofs.MvPolynomial.MvpolyMatrixRingHom7
import Proofs.NumberField.NumberFieldMod12
import Proofs.NumberField.NumberFieldMatrixLinearMapMem
import Proofs.Matrix.MatrixRingHomComplexEq5
import Proofs.Matrix.MatrixRingHomComputable
import Proofs.Matrix.MatrixRingHomList
import Proofs.Matrix.MatrixComputableList
import Proofs.Computability.PrimeComputableList3

set_option linter.unusedSectionVars false
open Module Matrix AuxNs2092.K aux_sym_1701 AuxNs1944 aux_sym_4240 aux_sym_4240.K
noncomputable section
namespace aux_sym_5196

theorem aux_iff_lem_1975 {g r : ℕ} (P : ℕ → Prop) : aux_sym_3755 (fun b => P (aux_sym_9982 g r b)) ↔
    ∀ a < r ^ g * r ^ g, ∃ b < r ^ g * r ^ g, listDef_75 g r a b ∧ P b := by
  refine ⟨fun h a u => ?_, fun h a => ?_⟩
  · obtain ⟨b, v, w⟩ := h ((aux_sym_9982 g r).symm ⟨a, u⟩)
    exact ⟨_, (aux_sym_9982 g r b).2, (aux_iff_lem_497 ⟨a, u⟩ _).1 (by rwa [Equiv.symm_apply_apply]), w⟩
  · obtain ⟨b, u, v, w⟩ := h _ (aux_sym_9982 g r a).2
    refine ⟨(aux_sym_9982 g r).symm ⟨b, u⟩, ?_, by simpa using w⟩
    have := (aux_iff_lem_497 (aux_sym_9982 g r a) ⟨b, u⟩).2 v
    rwa [Equiv.symm_apply_apply] at this

theorem computable_list_iff_of_ring_hom_lem {Ω : Type} [Field Ω] (e : aux_sym_4014 →+* Ω)
    {A : (aux_sym_4014 × ℕ × ℕ) × ℕ × ℕ → List (List (List ℕ × aux_sym_4014))} (ζ : aux_sym_4014) (g r D N : ℕ)
    (hA : ∀ (l : ℕ) (x : List ℕ → Ω),
      (∀ w ∈ A ((ζ, g, r), l, N), (w.map fun t => x t.1 * e t.2).sum = 0) ↔
        ∀ M : Fin g → Fin g → ℤ, (∑ i, M i i).toNat ≤ N →
          ∑ m : Fin l → aux_sym_6119 (Fin g) r, x (List.ofFn fun j => aux_sym_9982 g r (m j)) * row m (e ζ) M = 0)
    (Y : ℕ → Ω) (n : ℕ) (hn : n = r ^ g * r ^ g) :
    (∀ l < D + 1, ∀ x : ℕ → Ω,
      (∀ w ∈ A ((ζ, g, r), l, N), (w.map fun t => x (Encodable.encode t.1) * e t.2).sum = 0) →
      ((List.range (n ^ l)).map fun j =>
        x (Encodable.encode ((List.range l).map fun i => j / n ^ i % n)) *
        (((List.range l).map fun i => j / n ^ i % n).map Y).prod).sum = 0) ↔
      AuxNs2290 (e ζ) D N fun b => Y (aux_sym_9982 g r b) := by
  subst hn
  refine forall_congr' fun l => imp_congr Nat.lt_succ_iff ?_
  have j : Function.Injective fun m : Fin l → aux_sym_6119 (Fin g) r =>
      Encodable.encode (List.ofFn fun j => (aux_sym_9982 g r (m j) : ℕ)) := fun m m' h =>
    _root_.funext fun j => (aux_sym_9982 g r).injective
      (Fin.ext (congrFun (List.ofFn_injective (Encodable.encode_injective h)) j))
  rw [j.surjective_comp_right.forall]
  refine forall_congr' fun x => imp_congr ?_ ?_
  · simpa only [Nat.cast_le, Function.comp_apply] using hA l fun s => x (Encodable.encode s)
  · rw [← list_sum_lem_2 g r l fun s => x (Encodable.encode s) * (s.map Y).prod]
    simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]

attribute [local irreducible] Computable

open aux_sym_3053.U in
theorem aux_ne_zero_lem_647 [Primcodable aux_sym_4014] {e : AuxNs2209} (he : AuxNs856 e) :
    aux_sym_3053.U.aux_sym_7622 e fun (a : (aux_sym_4014 × ℕ × ℕ) × ℕ × ℕ) l _ V =>
      aux_sym_3755 (fun b => V 0 (aux_sym_9982 a.1.2.1 a.1.2.2 b) ≠ 0) ∧
        AuxNs2290 (e l a.1.1) a.2.1 a.2.2 fun b => V 0 (aux_sym_9982 a.1.2.1 a.1.2.2 b) := by
  have := he.aux_lem_23497
  obtain ⟨A, hA, h⟩ := ring_hom_computable_iff_lem
  obtain ⟨n, en⟩ : ∃ n : (aux_sym_4014 × ℕ × ℕ) × ℕ × ℕ → ℕ,
    n = fun a => a.1.2.2 ^ a.1.2.1 * a.1.2.2 ^ a.1.2.1 := ⟨_, rfl⟩
  have hn : Computable n := by rw [en]; fun_prop
  have r : ComputablePred fun z : (((aux_sym_4014 × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ =>
      listDef_75 z.1.1.1.2.1 z.1.1.1.2.2 z.1.2 z.2 :=
    aux_sym_7783.aux_lem_18339 aux_lem_3906 (g := fun z : (((aux_sym_4014 × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ => (z.1.1.1.2, z.1.2, z.2))
      (by fun_prop)
  have a₁ : aux_sym_7622 e fun (a : (aux_sym_4014 × ℕ × ℕ) × ℕ × ℕ) l _ V => ∀ i < n a, ∃ j < n a,
      listDef_75 a.1.2.1 a.1.2.2 i j ∧ ¬ V 0 j = 0 :=
    .lt_of_computable_lem_3 hn (.lt_of_computable_lem_6 (hn.comp .fst) (.aux_decl_400 (.const r) ((aux_sym_2464.aux_sym_353 0 Computable.snd).eq .aux_sym_256).aux_decl_246))
  have h₁ : Computable fun x : ((aux_sym_4014 × ℕ × ℕ) × ℕ × ℕ) × ℕ => A (x.1.1, x.2, x.1.2.2) :=
    hA.comp (by fun_prop)
  have a₃ : aux_sym_7622 e fun (x : ((aux_sym_4014 × ℕ × ℕ) × ℕ × ℕ) × ℕ) l _ V => ∀ w ∈ A (x.1.1, x.2, x.1.2.2),
      (w.map fun t => V 0 (Encodable.encode t.1) * e l t.2).sum = 0 :=
    .mem_of_computable_list_lem_5 h₁ ((aux_sym_2464.sum_of_computable_list_lem ((aux_sym_2464.aux_sym_353 0 (aux_sym_7783.aux_decl_126 (Computable.fst.comp .snd))).mul
      (.const (Computable.snd.comp .snd))) .snd).eq .aux_sym_256)
  have h₂ : Computable fun z : (((aux_sym_4014 × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ =>
      (List.range z.1.2).map fun i => z.2 / n z.1.1 ^ i % n z.1.1 := by fun_prop
  have h₃ : Computable fun x : ((aux_sym_4014 × ℕ × ℕ) × ℕ × ℕ) × ℕ => List.range (n x.1 ^ x.2) := by
    fun_prop
  have a₄ : aux_sym_7622 e fun (x : ((aux_sym_4014 × ℕ × ℕ) × ℕ × ℕ) × ℕ) l _ V =>
      ((List.range (n x.1 ^ x.2)).map fun j =>
        V 0 (Encodable.encode ((List.range x.2).map fun i => j / n x.1 ^ i % n x.1)) *
        (((List.range x.2).map fun i => j / n x.1 ^ i % n x.1).map (V 1)).prod).sum = 0 :=
    (aux_sym_2464.sum_of_computable_list_lem ((aux_sym_2464.aux_sym_353 0 (aux_sym_7783.aux_decl_126 h₂)).mul (aux_sym_2464.aux_sym_381 (aux_sym_2464.aux_sym_353 1 Computable.snd) h₂)) h₃).eq
      .aux_sym_256
  have a₅ : aux_sym_7622 e fun (a : (aux_sym_4014 × ℕ × ℕ) × ℕ × ℕ) l _ V => ∀ k < a.2.1 + 1, ∀ x : ℕ → PadicAlgCl l,
      (∀ w ∈ A (a.1, k, a.2.2), (w.map fun t => x (Encodable.encode t.1) * e l t.2).sum = 0) →
      ((List.range (n a ^ k)).map fun j =>
        x (Encodable.encode ((List.range k).map fun i => j / n a ^ i % n a)) *
        (((List.range k).map fun i => j / n a ^ i % n a).map (V 0)).prod).sum = 0 :=
    .lt_of_computable_lem_3 (by fun_prop) (.all (a₃.aux_lem_508 a₄))
  refine (a₁.aux_decl_400 a₅).aux_lem_20008 ?_
  rintro ⟨⟨ζ, g, r⟩, D, N⟩ l _ V
  subst en
  exact and_congr (aux_iff_lem_1975 fun j => V 0 j ≠ 0).symm
    (computable_list_iff_of_ring_hom_lem _ ζ g r D N (fun k x => h ζ g r k N _ _ x) (V 0) _ rfl)

open aux_sym_3053.U in
theorem list_ne_zero_lem_3 [Primcodable aux_sym_4014] {e : AuxNs2209} (he : AuxNs856 e) :
    ComputablePred fun a : ((aux_sym_4014 × ℕ × ℕ) × ℕ × ℕ) × List aux_sym_4014 =>
      aux_sym_3755 (fun b => a.2.getD (aux_sym_9982 a.1.1.2.1 a.1.1.2.2 b) 0 ≠ 0) ∧
        AuxNs2290 a.1.1.1 a.1.2.1 a.1.2.2 fun b => a.2.getD (aux_sym_9982 a.1.1.2.1 a.1.1.2.2 b) 0 := by
  have := he.aux_lem_23497
  have hn : Computable fun a : ((aux_sym_4014 × ℕ × ℕ) × ℕ × ℕ) × List aux_sym_4014 =>
      a.1.1.2.2 ^ a.1.1.2.1 * a.1.1.2.2 ^ a.1.1.2.1 := by fun_prop
  have hc : Computable fun x : (((aux_sym_4014 × ℕ × ℕ) × ℕ × ℕ) × List aux_sym_4014) × ℕ => x.1.2.getD x.2 0 := by
    fun_prop
  have d : aux_sym_7622 e fun (a : ((aux_sym_4014 × ℕ × ℕ) × ℕ × ℕ) × List aux_sym_4014) l _ _ => ∀ w : ℕ → PadicAlgCl l,
      (∀ i < a.1.1.2.2 ^ a.1.1.2.1 * a.1.1.2.2 ^ a.1.1.2.1, w i = e l (a.2.getD i 0)) →
      aux_sym_3755 (fun b => w (aux_sym_9982 a.1.1.2.1 a.1.1.2.2 b) ≠ 0) ∧
        AuxNs2290 (e l a.1.1.1) a.1.2.1 a.1.2.2 fun b => w (aux_sym_9982 a.1.1.2.1 a.1.1.2.2 b) :=
    .all ((aux_sym_7622.lt_of_computable_lem_3 hn ((aux_sym_2464.aux_sym_353 0 Computable.snd).eq (.const hc))).aux_lem_508 ((aux_ne_zero_lem_647 he).comp .fst))
  refine (aux_sym_7783.aux_lem_18339 (d.aux_sym_7016 he) (g := fun a => (a, 2)) (by fun_prop)).of_eq ?_
  rintro ⟨⟨⟨ζ, g, r⟩, D, N⟩, L⟩
  have k : (aux_sym_3755 (fun b => e 2 (L.getD (aux_sym_9982 g r b) 0) ≠ 0) ∧
      AuxNs2290 (e 2 ζ) D N fun b => e 2 (L.getD (aux_sym_9982 g r b) 0)) ↔
      aux_sym_3755 (fun b => L.getD (aux_sym_9982 g r b) 0 ≠ 0) ∧ AuxNs2290 ζ D N fun b => L.getD (aux_sym_9982 g r b) 0 := by
    rw [of_ring_hom_lem_135]
    simp only [_root_.map_ne_zero, ← map_prod, ← map_mul, ← map_sum, _root_.map_eq_zero, K.AuxNs2290]
  refine ⟨fun ⟨_, h⟩ => k.1 (h _ fun _ _ => rfl), fun h => ⟨inferInstance, fun w hw => ?_⟩⟩
  simp only [fun b : aux_sym_6119 (Fin g) r => hw _ (aux_sym_9982 g r b).2]
  exact k.2 h

end aux_sym_5196

end
