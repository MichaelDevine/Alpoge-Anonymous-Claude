import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly109
import Proofs.MvPolynomial.MvpolyIdealFinsetEq8
import Proofs.MvPolynomial.MvpolyIdealLocalizationNonempty2
import Proofs.MvPolynomial.MvpolyIdealLocalization10
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly119

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace AuxNs2186.AuxNs5619.Y
open MvPolynomial Set IntermediateField
open AuxNs5378 (AuxNs30 aux_sym_10453 U aux_le_lem_2112 aux_sym_604)
open aux_sym_10583 (aux_sym_407)
open AuxNs5946 (aux_sym_7787)
open AuxNs2186.S (aux_decl_671)
open AuxNs2186.W (aux_sym_5701)
open Fintype (card)
open scoped Classical

theorem of_finset_option_lem_3 (aux_sym_4173 : AuxNs2186.Y.mvpolyOptionAevalDef_11) (down : aux_sym_9017.AuxNs5791) (sub : aux_sym_9017.auxDef_6731) {K W W' σ : Type} [Field K] [Field W] [Field W'] [Algebra aux_sym_7787 K]
    [Algebra K W] [Algebra K W'] [Fintype σ] {M : Finset (Option σ →₀ ℕ)} {r r' : M → K} {w : Option σ → W} {w' : Option σ → W'}
    (t : adjoin K (range w) = ⊤) (t' : adjoin K (range w') = ⊤) (i : AlgebraicIndependent K (w ∘ some))
    (i' : AlgebraicIndependent K (w' ∘ some)) (le : aux_sym_407 aux_sym_7787 r' ≤ aux_sym_407 aux_sym_7787 r) (z : aeval w (aux_sym_68 r) = 0) (z' : aeval w' (aux_sym_68 r') = 0)
    (n : aux_sym_68 r ≠ 0) (d : ∀ m ∈ M, m none ≤ aux_decl_671 K w) (gt : GT.auxDef_13048 K W) : GT.auxDef_13048 K W' := by
  obtain ⟨F, _, _, j, p, aux_sym_5862, rfl⟩ := gen (k := aux_sym_7787) r
  obtain ⟨F', _, _, j', p', tp', rfl⟩ := gen (k := aux_sym_7787) r'
  rw [aux_lem_29514, aux_lem_29514] at le
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 F).injective
  have : CharZero F' := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 F').injective
  let _ : Algebra F K := j.toRingHom.toAlgebra
  let _ : Algebra F' K := j'.toRingHom.toAlgebra
  let _ : Algebra F W := ((algebraMap K W).comp (algebraMap F K)).toAlgebra
  let _ : Algebra F' W' := ((algebraMap K W').comp (algebraMap F' K)).toAlgebra
  have : IsScalarTower F K W := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F' K W' := .of_algebraMap_eq fun _ => rfl
  obtain ⟨E, _, _, a, v, aux_sym_5955, rfl⟩ := gen (k := F) w
  obtain ⟨E', _, _, a', v', h_step_4112, rfl⟩ := gen (k := F') w'
  let _ : Algebra aux_sym_7787 E' := ((algebraMap F' E').comp (algebraMap aux_sym_7787 F')).toAlgebra
  have : IsScalarTower aux_sym_7787 F' E' := .of_algebraMap_eq fun _ => rfl
  have e : aux_sym_68 (j ∘ p) = MvPolynomial.map (algebraMap F K) (aux_sym_68 p) := (eq_of_ring_hom_lem_246 (algebraMap F K) p).symm
  have e' : aux_sym_68 (j' ∘ p') = MvPolynomial.map (algebraMap F' K) (aux_sym_68 p') := (eq_of_ring_hom_lem_246 (algebraMap F' K) p').symm
  rw [e] at z n
  rw [e'] at z'
  obtain ⟨n1, d1, g1⟩ := aux_sym_9054 down aux_sym_5955 t i z n gt
  refine up sub t' (aux_sym_4173 aux_sym_7787 F' E' F E M σ (aux_sym_68 X) p' p v' v tp' aux_sym_5862 le h_step_4112 aux_sym_5955 (low i' z').1 (low i z).1 ?_ ?_ ?_
    ((aux_le_lem_7433 _ d).trans d1) g1)
  · rw [mvpoly_alg_hom_eq_lem_37]
    exact (low i' z').2
  · rw [mvpoly_alg_hom_eq_lem_37]
    exact (low i z).2
  · rwa [mvpoly_alg_hom_eq_lem_37]

def aux_sym_135 (s : ℕ) : ℕ := (s + 2) ^ 2 ^ (s + 16)
def aux_sym_1749 (s : ℕ) : ℕ := U 9 s + (s + 1) * (aux_sym_135 s + 2) ^ s + aux_sym_135 s + s
def aux_sym_4537 (s : ℕ) : ℕ := (aux_sym_1749 s + 1) ^ (s + 1)
def aux_sym_2030 (s : ℕ) : ℕ := (aux_sym_1749 s + 9) * (aux_sym_4537 s + s)

theorem bound (s : ℕ) : U 35 (U 20 (U 9 (U 9 (U 3 (99 * (aux_sym_2030 s + 1)))))) ≤ AuxNs2186.W.aux_sym_2532 7 (100 ^ 3) s := by
  have c : aux_sym_5701 7 4 s (aux_sym_135 s) := .pow (.aux_decl_289 .aux_decl_256) (.pow .aux_sym_373 (.add .aux_decl_256 .aux_sym_373))
  have u : aux_sym_5701 7 203 s (U 9 s) := aux_sym_5701.mono (AuxNs2186.AuxNs5879.W.aux_sym_9453 9 s)
  have c1 : aux_sym_5701 7 200 s (aux_sym_135 s) := c.mono
  have c2 : aux_sym_5701 7 204 s (aux_sym_135 s) := c.mono
  have b : aux_sym_5701 7 206 s (aux_sym_1749 s) := .add (.add (.add u (.mul (.aux_decl_289 .aux_decl_256) (.pow (.aux_decl_289 c1) .aux_decl_256))) c2) .aux_decl_256
  have m : aux_sym_5701 7 208 s (aux_sym_4537 s) := .pow (.aux_decl_289 b) (.aux_decl_289 .aux_decl_256)
  have aux_sym_8407 : aux_sym_5701 7 208 s (aux_sym_1749 s) := b.mono
  have p : aux_sym_5701 7 210 s (aux_sym_2030 s) := .mul (.add aux_sym_8407 .aux_sym_373) (.add m .aux_decl_256)
  have g : aux_sym_5701 7 212 s (99 * (aux_sym_2030 s + 1)) := .mul .aux_sym_373 (.aux_decl_289 p)
  generalize 99 * (aux_sym_2030 s + 1) = x at g
  have h : U 35 (U 20 (U 9 (U 9 (U 3 x)))) ≤ U 76 x :=
    aux_sym_604 (b := 41) (aux_sym_604 (b := 21) (aux_sym_604 (b := 12) (aux_sym_604 (b := 3) le_rfl)))
  exact aux_sym_5701.mono (aux_sym_5701.aux_sym_387 (h.trans (AuxNs2186.AuxNs5879.W.aux_sym_9453 76 x)) g)

theorem aux_sym_10951 (s : ℕ) : s ≤ aux_sym_135 s ∧ aux_sym_1749 s < aux_sym_4537 s ∧ (U 9 s + 1) ^ s ≤ aux_sym_4537 s ∧ U 9 s * ((U 9 s + 1) ^ s + s) ≤ aux_sym_2030 s ∧ aux_sym_4537 s + s ≤ aux_sym_2030 s ∧
    (s + 2) * aux_sym_4537 s ≤ aux_sym_2030 s ∧ U 9 s + (s + 1) * (aux_sym_135 s + 2) ^ s + aux_sym_135 s + s = aux_sym_1749 s := by
  have e : U 9 s + (s + 1) * (aux_sym_135 s + 2) ^ s + aux_sym_135 s + s = aux_sym_1749 s := rfl
  have a : (U 9 s + 1) ^ s ≤ aux_sym_4537 s := (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ s))
  exact ⟨(Nat.le_add_right s 2).trans (Nat.le_self_pow (Nat.two_pow_pos _).ne' _), Nat.le_self_pow (Nat.succ_ne_zero s) _, a,
    Nat.mul_le_mul (by omega) (by omega), Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul (by omega) (by omega), e⟩

theorem first (aux_sym_5510 : AuxNs2186.S.mvpolyAlgHomOptionDef_2) (aux_sym_6970 : AuxNs2186.S.mvpolyIdealOptionDef_3) (va : AuxNs2186.AuxNs6091.auxDef_5693) {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {N s c B e : ℕ} {X : Set (Fin N → K)} (cut : aux_sym_9017.AuxStruct27.AuxNs200 s X) (h : aux_sym_9017.AuxStruct27.AuxNs4911 e X) (aux_sym_7769 : (s + 2) ^ 2 ^ (N + 16) ≤ c)
    (n1 : s ≤ c) (aux_sym_6544 : c ≤ B) (aux_sym_1186 : (N + 1) * (c + 2) ^ N ≤ B) :
    ∃ (L W : Type) (_ : Field L) (_ : Field W) (_ : Algebra K L) (_ : Algebra K W) (ξ : Fin N → L) (d : ℕ) (w : Option (Fin d) → W)
      (M : Finset (Fin N →₀ ℕ)) (M' : Finset (Option (Fin d) →₀ ℕ)) (co : Option (Option (Fin d)) → M → K) (r : M' → K),
      d ≤ N ∧ Nonempty (Fin d) ∧ (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ m ∈ M, m.degree ≤ B) ∧ (∀ m ∈ M', m.degree ≤ B) ∧
      aeval ξ (aux_sym_68 (co none)) ≠ 0 ∧ (AlgebraicIndependent K fun o => aeval ξ (aux_sym_68 (co (some (some o)))) / aeval ξ (aux_sym_68 (co none))) ∧
      aeval (fun o => aeval ξ (aux_sym_68 (co (some o))) / aeval ξ (aux_sym_68 (co none))) (aux_sym_68 r) = 0 ∧ adjoin K (range w) = ⊤ ∧
      AlgebraicIndependent K (w ∘ some) ∧ aeval w (aux_sym_68 r) = 0 ∧ aux_sym_68 r ≠ 0 ∧ (∀ m ∈ M', m none ≤ aux_decl_671 K w) ∧ GT.auxDef_13048 K W := by
  obtain ⟨L, _, _, ξ₁, a₁, b₁, W, h_step_37497, -, -, hW, aux_sym_5737, gt⟩ := h
  obtain ⟨L₀, _, _, j₀, ξ, h_step_9543, rfl⟩ := gen (k := K) ξ₁
  have hξ : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0 := fun P =>
    (SetLike.ext_iff.1 (aux_lem_29514 j₀ ξ) P).symm.trans (h_step_37497 P)
  have le : W ≤ j₀.fieldRange := hW.trans_le (adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    exact div_mem ⟨_, comp_aeval_apply ξ j₀ _⟩ ⟨_, comp_aeval_apply ξ j₀ _⟩))
  have j : W →ₐ[K] L₀ := ((AlgEquiv.ofInjectiveField j₀).symm : j₀.range →ₐ[K] L₀).comp (inclusion le)
  obtain ⟨d, hd, w, aux_sym_8248, aux_sym_8790, hw⟩ := aux_sym_5510 va K L₀ N s _ ξ cut hξ h_step_9543 W gt ⟨j⟩
  obtain ⟨a, b, aux_sym_572, aux_sym_3338, aux_sym_3389, hab⟩ := hw j
  have aux_sym_7117 : j ∘ w = fun o => aeval ξ (a o) / aeval ξ b := _root_.funext hab
  have ind : AlgebraicIndependent K ((j ∘ w) ∘ some) := aux_sym_8248.1.map' j.injective
  have dp : ¬ AlgebraicIndependent K (j ∘ w) := fun i => aux_sym_242 aux_sym_8248 (.of_comp j i)
  obtain ⟨R, hR, aux_sym_2682, aux_sym_7674⟩ : ∃ R, aux_sym_407 K (j ∘ w) = Ideal.span {R} ∧ R.degreeOf none = aux_decl_671 K (j ∘ w) ∧
      R.totalDegree ≤ (N + 1) * (c + 2) ^ N := by
    rw [aux_sym_7117] at ind dp ⊢
    exact aux_sym_6970 K L₀ N s _ ξ cut hξ h_step_9543 c n1 (Fin d) a b (fun o => (aux_sym_572 o).trans aux_sym_7769) (aux_sym_3338.trans aux_sym_7769) ind dp
  have aux_sym_7579 : R ≠ 0 := fun z => dp (algebraicIndependent_iff.2 fun P hP => by
    have : P ∈ Ideal.span {R} := hR.le hP
    rwa [z, Ideal.mem_span_singleton, zero_dvd_iff] at this)
  have aux_sym_6736 : R ∈ aux_sym_407 K (j ∘ w) := hR.ge (Ideal.mem_span_singleton_self R)
  obtain ⟨M, co, aux_sym_1133, aux_sym_8077⟩ := box (B := B) (fun o : Option (Option (Fin d)) => o.elim b a) fun o => by
    cases o with
    | none => exact (aux_sym_3338.trans aux_sym_7769).trans aux_sym_6544
    | some o => exact ((aux_sym_572 o).trans aux_sym_7769).trans aux_sym_6544
  obtain ⟨M', aux_sym_9011, h_step_25042, h_step_15901⟩ := box (B := B) (fun _ : Unit => R) fun _ => aux_sym_7674.trans aux_sym_1186
  have aux_sym_4404 : ∀ m ∈ M', m none ≤ aux_decl_671 K w := fun m hm =>
    ((h_step_25042 m hm).2.elim fun _ h => monomial_le_degreeOf none h).trans (aux_sym_2682.trans_le (le_of_alg_hom_option_lem j aux_sym_8248))
  have aux_sym_7689 : aeval w R = 0 := (aux_lem_29514 j w).le aux_sym_6736
  rw [aux_sym_7117] at ind aux_sym_6736
  have e1 : aux_sym_68 (co none) = b := aux_sym_8077 none
  have e2 : ∀ o, aux_sym_68 (co (some o)) = a o := fun o => aux_sym_8077 (some o)
  have aux_sym_7858 : aux_sym_68 (aux_sym_9011 ()) = R := h_step_15901 ()
  refine ⟨L₀, W, inferInstance, inferInstance, inferInstance, inferInstance, ξ, d, w, M, M', co, aux_sym_9011 (), hd, aux_sym_5 aux_sym_5737 aux_sym_8248, hξ,
    fun m hm => (aux_sym_1133 m hm).1, fun m hm => (h_step_25042 m hm).1, ?_⟩
  simp only [e1, e2, aux_sym_7858]
  exact ⟨aux_sym_3389, ind, aux_sym_6736, aux_sym_8790, aux_sym_8248.1, aux_sym_7689, aux_sym_7579, aux_sym_4404, gt⟩

theorem aux_decl_348 {K L : Type} [Field K] [Field L] [Algebra K L] {N d : ℕ} {X : Set (Fin N → K)} {ξ : Fin N → L}
    (hξ : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) (A : Option (Option (Fin d)) → MvPolynomial (Fin N) K) (o : Fin d)
    {R : MvPolynomial (Option (Fin d)) K} (ind : AlgebraicIndependent K fun o => aeval ξ (A (some (some o))) / aeval ξ (A none))
    (hR : aeval (fun o => aeval ξ (A (some o)) / aeval ξ (A none)) R = 0)
    (H : ∀ (W : Type) [Field W] [Algebra K W] (v : Option (Fin d) → W), adjoin K (range v) = ⊤ → AlgebraicIndependent K (v ∘ some) →
      aeval v R = 0 → GT.auxDef_13048 K W) : ∃ e, aux_sym_9017.AuxStruct27.AuxNs4911 e X := by
  obtain ⟨f, hf⟩ := aux_sym_287 d (d + 1 + ∑ o, (A o).totalDegree) (by omega)
  have dA : ∀ o, (A o).totalDegree ≤ d + 1 + ∑ o, (A o).totalDegree := fun o =>
    (Finset.single_le_sum (f := fun o => (A o).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans (Nat.le_add_left _ _)
  obtain ⟨u, hu⟩ : ∃ u : Option (Fin d) → L, u = fun o => aeval ξ (A (some o)) / aeval ξ (A none) := ⟨_, rfl⟩
  have e0 : adjoin K (range u) = adjoin K (range fun i => aeval ξ (A (some (f i))) / aeval ξ (A none)) := by
    rw [← hf.range_comp u, hu]
    rfl
  have aux_sym_6283 : AlgebraicIndependent K (u ∘ some) := by
    rw [hu]
    exact ind
  rw [← hu] at hR
  obtain ⟨v, aux_sym_5955, aux_sym_6589⟩ := top (k := K) u rfl
  have e1 : (adjoin K (range u)).val ∘ v = u := _root_.funext aux_sym_6589
  refine ⟨_, L, inferInstance, inferInstance, ξ, fun i => A (some (f i)), A none, adjoin K (range u), hξ, fun i => dA _, dA _, e0,
    fun h => ?_, H _ v aux_sym_5955 (.of_comp (adjoin K (range u)).val ?_) ((aux_lem_29514 (adjoin K (range u)).val v).le ?_)⟩
  · obtain ⟨x, hx⟩ := mem_bot.1 (h.le (subset_adjoin _ _ ⟨some o, rfl⟩))
    exact aux_sym_6283.transcendental o (by
      have := isAlgebraic_algebraMap (A := L) x
      rwa [hx] at this)
  · rw [← Function.comp_assoc, e1]
    exact aux_sym_6283
  · rw [e1]
    exact hR

set_option maxHeartbeats 400000 in
theorem mid (aux_sym_5510 : AuxNs2186.S.mvpolyAlgHomOptionDef_2) (aux_sym_6970 : AuxNs2186.S.mvpolyIdealOptionDef_3) (aux_sym_4173 : AuxNs2186.Y.mvpolyOptionAevalDef_11) (down : aux_sym_9017.AuxNs5791) (sub : aux_sym_9017.auxDef_6731) (aux_sym_5331 : AuxNs5378.auxDef_4762) (aux_sym_3597 : AuxNs5378.aux_sym_1728)
    (h_step_15251 : AuxNs5378.submoduleIdealAlgHomDef_2) (cmp : AuxNs5378.auxDef_10406) (h_step_40174 : AuxNs5378.mvpolyIdealOptionDef) (va : AuxNs2186.AuxNs6091.auxDef_5693) {K ι : Type} [Field K] [Algebra aux_sym_7787 K]
    [IsAlgClosed K] [Uncountable K] [Fintype ι] {N s c B m g e : ℕ} {T : Set (MvPolynomial (ι ⊕ Fin N) aux_sym_7787)} {κ η : ι → K}
    (hs : card ι + N ≤ s) (hT : ∀ A ∈ T, AuxNs30 s A) (hη : AuxNs5378.AuxNs1704 s η) (hκ : AuxNs5378.aux_sym_11009 (U 35 (U 20 (U 9 (U 9 (U 3 g))))) (aux_sym_407 aux_sym_7787 η) κ)
    (h : aux_sym_9017.AuxStruct27.AuxNs4911 e (AuxNs2186.Y.aux_sym_304 T κ)) (hm : (B + 1) ^ (s + 1) ≤ m) (aux_sym_9071 : 9 * ((s + 2) * m + m + s + B) + 9 ≤ g)
    (n : (s + 2) ^ 2 ^ (N + 16) ≤ c ∧ s ≤ c ∧ c ≤ B ∧ (N + 1) * (c + 2) ^ N ≤ B ∧
      9 * (U 9 s * ((U 9 s + 1) ^ s + s) + (U 9 s + 1) ^ s + U 9 s) + 9 ≤ g) : ∃ e, aux_sym_9017.AuxStruct27.AuxNs4911 e (AuxNs2186.Y.aux_sym_304 T η) := by
  have : Algebra.IsAlgebraic ℚ aux_sym_7787 := AlgebraicClosure.isAlgebraic ℚ
  have : Countable aux_sym_7787 := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ aux_sym_7787).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 K).injective
  have cut : aux_sym_9017.AuxStruct27.AuxNs200 s (AuxNs2186.Y.aux_sym_304 T κ) := ⟨ev κ '' T, by
    rintro _ ⟨A, a, rfl⟩
    exact (aux_lem_3395 κ A).trans (hT A a).1, Set.ext fun x => by
      simp only [AuxNs2186.Y.aux_sym_304, mem_setOf_eq, forall_mem_image, aeval_eval_eq_of_mvpoly_lem_56]⟩
  obtain ⟨L, W, _, _, _, _, ξ, d, w, M, M', co, r, hd, ⟨o⟩, hξ, aux_sym_1133, h_step_25042, aux_sym_3389, ind, aux_sym_6736, aux_sym_8790, aux_sym_5892, aux_sym_7689, aux_sym_7579, aux_sym_4404, gt⟩ :=
    first aux_sym_5510 aux_sym_6970 va cut h n.1 n.2.1 n.2.2.1 n.2.2.2.1
  have pr := aux_sym_4779 aux_sym_5331 aux_sym_3597 h_step_15251 (g := g) (X := AuxNs2186.Y.aux_sym_304 T κ) (κ := κ) (η := η) (by simpa using hs) hT n.2.2.2.2
    ((hκ.aux_sym_10448 (AuxNs5378.aux_sym_11009.self η)).aux_sym_19 ((aux_le_lem_2112 20 _).trans (aux_le_lem_2112 35 _))) (fun _ => Iff.rfl) hξ
  clear n
  have g1 : g ≤ U 9 (U 9 (U 3 g)) := (aux_le_lem_2112 3 g).trans ((aux_le_lem_2112 9 _).trans (aux_le_lem_2112 9 _))
  have aux_sym_3979 : card M ≤ m := (aux_lem_451 aux_sym_1133).trans ((Nat.pow_le_pow_right (Nat.succ_pos B) (by simp; omega)).trans hm)
  have cM' : card M' ≤ m := (aux_lem_451 h_step_25042).trans ((Nat.pow_le_pow_right (Nat.succ_pos B) (by simp; omega)).trans hm)
  clear hm
  have aux_sym_3453 : card (Option (Option (Fin d)) × M ⊕ M') ≤ (s + 2) * m + m := by
    rw [Fintype.card_sum, Fintype.card_prod]
    exact add_le_add (Nat.mul_le_mul (by simp; omega) aux_sym_3979) cM'
  generalize (s + 2) * m = q at aux_sym_9071 aux_sym_3453
  obtain ⟨c', aux_sym_10448, le'⟩ := aux_sym_7916 cmp h_step_40174 (fun k E _ _ _ _ _ _ => AuxNs2186.AuxNs993.Y.aux_sym_240 k K E)
    (Sum.elim (fun q : Option (Option (Fin d)) × M => co q.1 q.2) r) (by omega) (hη.mono (by omega)) hκ
  obtain ⟨L', _, _, aux_sym_444, h_step_22524, -⟩ := aux_decl_187 (vanishingIdeal K {x | ∀ A ∈ T, aeval (Sum.elim η x) A = 0})
  have h_step_26704 : ∀ P, aeval aux_sym_444 P = 0 ↔ ∀ x ∈ AuxNs2186.Y.aux_sym_304 T η, eval x P = 0 := fun P => (SetLike.ext_iff.1 h_step_22524 P).trans (by
    simp only [mem_vanishingIdeal_iff, aeval_eq_eval, AuxNs2186.Y.aux_sym_304])
  have c0 : card (ι ⊕ (Option (Option (Fin d)) × M ⊕ M')) = card ι + card (Option (Option (Fin d)) × M ⊕ M') := Fintype.card_sum
  have c1 : card (Fin N) = N := Fintype.card_fin N
  have c2 : card (Fin d) = d := Fintype.card_fin d
  obtain ⟨aux_sym_6283, hR'⟩ := aux_sym_79 aux_sym_5331 aux_sym_3597 (τ := ι ⊕ (Option (Option (Fin d)) × M ⊕ M')) (M := M) (M' := M') (g := g) (T := T)
    (X := AuxNs2186.Y.aux_sym_304 T κ) (X' := AuxNs2186.Y.aux_sym_304 T η) (ξ := ξ) (aux_sym_444 := aux_sym_444)
    (z := Sum.elim κ (Sum.elim (fun q : Option (Option (Fin d)) × M => co q.1 q.2) r)) (z' := Sum.elim η c')
    Sum.inl (fun o m => Sum.inr (Sum.inl (o, m))) (fun m => Sum.inr (Sum.inr m))
    (fun A h => (hT A h).mono (by omega)) (fun m hm => (aux_sym_1133 m hm).trans_lt (by omega))
    (fun m hm => (h_step_25042 m hm).trans_lt (by omega)) (by omega) aux_sym_10448 (fun _ => Iff.rfl) hξ (fun _ => Iff.rfl) h_step_26704 aux_sym_3389 ind aux_sym_6736
  refine aux_decl_348 h_step_26704 (fun o => aux_sym_68 (Sum.elim η c' ∘ fun m : M => Sum.inr (Sum.inl (o, m)))) o aux_sym_6283 hR' fun W' _ _ v aux_sym_5955 aux_sym_1850 aux_sym_529 =>
    of_finset_option_lem_3 aux_sym_4173 down sub (r := r) (r' := Sum.elim η c' ∘ fun m : M' => Sum.inr (Sum.inr m)) aux_sym_8790 aux_sym_5955 aux_sym_5892 aux_sym_1850 (fun P hP => ?_) aux_sym_7689 aux_sym_529 aux_sym_7579 aux_sym_4404 gt
  exact (aeval_rename (fun m => Sum.inr (Sum.inr m)) (Sum.elim κ (Sum.elim (fun q : Option (Option (Fin d)) × M => co q.1 q.2) r)) P).symm.trans
    (le' ((aeval_rename (fun m => Sum.inr (Sum.inr m)) (Sum.elim η c') P).trans hP))

theorem aux_sym_1320 (aux_sym_5510 : AuxNs2186.S.mvpolyAlgHomOptionDef_2) (aux_sym_6970 : AuxNs2186.S.mvpolyIdealOptionDef_3) (aux_sym_4173 : AuxNs2186.Y.mvpolyOptionAevalDef_11) (down : aux_sym_9017.AuxNs5791) (sub : aux_sym_9017.auxDef_6731) (aux_sym_5331 : AuxNs5378.auxDef_4762) (aux_sym_3597 : AuxNs5378.aux_sym_1728)
    (h_step_15251 : AuxNs5378.submoduleIdealAlgHomDef_2) (cmp : AuxNs5378.auxDef_10406) (h_step_40174 : AuxNs5378.mvpolyIdealOptionDef) : AuxNs2186.Y.auxDef_3619 := by
  intro va
  refine ⟨fun s => U 35 (U 20 (U 9 (U 9 (U 3 (99 * (aux_sym_2030 s + 1)))))), bound, ?_⟩
  intro s K ι _ _ _ _ _ N T κ hs hT η hη hκ h
  obtain ⟨e, h⟩ := h
  obtain ⟨n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878, aux_sym_6223, aux_sym_9923⟩ := aux_sym_10951 s
  have aux_sym_1793 : N ≤ s := (Nat.le_add_left N _).trans hs
  have h_step_30105 : (N + 1) * (aux_sym_135 s + 2) ^ N ≤ (s + 1) * (aux_sym_135 s + 2) ^ s :=
    Nat.mul_le_mul (Nat.succ_le_succ aux_sym_1793) (Nat.pow_le_pow_right (Nat.succ_pos _) aux_sym_1793)
  have h_step_11793 : (s + 2) ^ 2 ^ (N + 16) ≤ aux_sym_135 s :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right aux_sym_1793 16))
  refine mid aux_sym_5510 aux_sym_6970 aux_sym_4173 down sub aux_sym_5331 aux_sym_3597 h_step_15251 cmp h_step_40174 va (c := aux_sym_135 s) (B := aux_sym_1749 s) (m := aux_sym_4537 s) (g := 99 * (aux_sym_2030 s + 1)) hs hT hη hκ h
    le_rfl ?_ ⟨h_step_11793, n1, ?_, h_step_30105.trans ?_, ?_⟩
  all_goals
    clear h_step_30105 h_step_11793 hκ
    omega

end AuxNs2186.AuxNs5619.Y
