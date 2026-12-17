import Proofs.Polynomial.PolyLaurentRingHomIff
import Proofs.Polynomial.PolyPowerSeriesLaurentMem

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22)

def aux_sym_636 {P : Type} (S : Subalgebra ℂ (P → ℂ)) (p : P) : S →+* ℂ :=
  (Pi.evalRingHom (fun _ => ℂ) p).comp S.val.toRingHom

theorem mem_of_complex_lem_18 (aux_sym_4243 : aux_decl_748) {g : ℕ} {C : AuxStruct209 ℂ g} (hC : C.AuxNs91) (i : Fin g) : aux_sym_36 C i ∈ aux_sym_4531 C.ring :=
  ((aux_sym_4243 g C hC).2.1 _).2 (by simp [(aux_sym_4243 g C hC).1])

theorem complex_lem_277 (e : AuxStruct306) (aux_sym_4243 : aux_decl_748) (du : AuxNs266) {g : ℕ} (hg : 0 < g) {P : Type}
    (S : Subalgebra ℂ (P → ℂ)) {G : Finset ℕ} {C : P → AuxStruct209 ℂ g}
    (hC : ∀ p, (C p).AuxNs91 ∧ (C p).AuxNs285 ∧ (C p).aux_sym_7455 = G) (hc : ∀ j w, (fun p => (C p).c j w) ∈ S) :
    ∃ (u : P → AuxNs1909 (2 * g) (4 * g - 1)) (E : S[X]) (Q : Fin g → S[X]) (N : Fin g → Fin (2 * g) → S[X]),
      (∀ i, (fun p => (u p).1 i) ∈ S) ∧ ∀ p, ∃ (φ f : (C p).ring) (a : Fin g → (C p).ring) (D : ℂ[X]),
        AuxNs3650 φ f (u p) ∧ (∀ i, AuxNs5071 φ (a i) D (aux_sym_36 (C p) i)) ∧ (∃ T, E.eval₂ (aux_sym_636 S p) T ≠ 0) ∧
        ∀ T, E.eval₂ (aux_sym_636 S p) T ≠ 0 → ((u p).F T).Separable ∧ ∀ i, (Q i).eval₂ (aux_sym_636 S p) T ≠ 0 ∧
          ∀ w ∈ aux_sym_8060 φ T, (∑ j, (N i j).eval₂ (aux_sym_636 S p) T * w f ^ (j : ℕ)) / (Q i).eval₂ (aux_sym_636 S p) T =
            w (a i) / D.eval T := by
  rcases isEmpty_or_nonempty P with hP | hP
  · have hS : ∀ F : P → ℂ, F ∈ S := fun F => Subsingleton.elim 0 F ▸ S.zero_mem
    exact ⟨isEmptyElim, 0, 0, 0, fun _ => hS _, fun p => isEmptyElim p⟩
  have hk : 0 < 2 * g := by omega
  obtain ⟨u, hu₁, hu₂, -, hu⟩ := e.aux_sym_6335 g (2 * g) (4 * g - 1) P S G C 0 0 hk le_rfl (by omega)
    (fun p => ⟨(hC p).1, (hC p).2.2⟩) hc (fun _ => S.zero_mem) fun _ => S.zero_mem
  obtain ⟨C₀, hV, aux_sym_5060⟩ := e.family g P S G C (fun p => ⟨(hC p).1, (hC p).2.2⟩) hc
  obtain rfl : C = fun p => C₀.map (aux_sym_636 S p) := funext fun p => (aux_sym_5060 p).symm
  let φ (p : P) : (C₀.map (aux_sym_636 S p)).ring := ⟨_, aux_mem_lem_286 _ (2 * g)⟩
  let f (p : P) : (C₀.map (aux_sym_636 S p)).ring := ⟨_, aux_mem_lem_286 _ (2 * g + 1)⟩
  have aux_sym_7039 : ∀ p, AuxNs3650 (φ p) (f p) (u p) := fun p =>
    (hu p (φ p) (f p) (by simp [shift, φ]) (by simp [shift, f]) _).2 rfl
  let b : Fin (4 * g - 1) → S := fun i => ⟨_, hu₂ i⟩
  let D : S[X] := X ^ (4 * g - 1) + ∑ i, Polynomial.C (b i) * X ^ (i : ℕ)
  have hD : ∀ p, D.map (aux_sym_636 S p) = aux_decl_332 (u p).2 := fun p => by
    simp only [D, aux_decl_332, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
    rfl
  have hA := fun p => e.aux_sym_4016.1 g _ (hC p).1
  have hrep : ∀ i p, ∃ a, AuxNs5071 (φ p) a (D.map (aux_sym_636 S p)) (aux_sym_36 (C₀.map (aux_sym_636 S p)) i) := fun i p =>
    ((du _ g _ (φ p) (f p) _ (hA p) hk (aux_sym_7039 p).1 (aux_sym_7039 p).2.1).1 (mem_of_complex_lem_18 aux_sym_4243 (hC p).1 i).2).1 _
      (hD p ▸ (aux_sym_7039 p).2.2.2)
  choose a ha using hrep
  have hunit : IsUnit ((2 * g : ℕ) : S) := by
    rw [← map_natCast (algebraMap ℂ S)]
    exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 hk.ne')).map _
  have hinj : ∀ r, (∀ p, aux_sym_636 S p r = 0) → r = 0 := fun r hr => Subtype.ext (_root_.funext hr)
  choose a₀ hmem hlift using fun i => eq_of_poly_laurent_lem e.fld_1119 hinj hV hunit D i φ (a i) (fun p => (hC p).2.1.1) (ha i)
  obtain ⟨c, -, hF⟩ := e.aux_sym_9313 g (2 * g) (4 * g - 1) hk
  choose I Q N hQ using fun i => hF S C₀ _ _ (fun _ => a₀ i) hV (aux_mem_lem_286 _ _) (aux_mem_lem_286 _ _)
    (aux_lem_29748 e.fld_1119 hV le_rfl) (aux_lem_29748 e.fld_1119 hV (Nat.le_succ _)) fun _ => hmem i
  obtain ⟨E, hE⟩ := complex_eval_iff_lem_2 hk fun i => (⟨_, hu₁ i⟩ : S)
  refine ⟨u, E * D, fun i => Q i * D, fun i => N i ⟨0, hk⟩, hu₁, fun p => ?_⟩
  obtain ⟨hsep, aux_sym_8921⟩ := (e.fld_1465 _ g _ (φ p) (f p) (hA p) hk (aux_sym_7039 p).1 (aux_sym_7039 p).2.1).2.2.2 _ (u p) (aux_sym_7039 p).2.2.1
  have h_step_42058 := fun T => hE (aux_sym_636 S p) _ (u p) T rfl (aux_sym_8921 T).2.1
  refine ⟨φ p, f p, fun i => a i p, _, aux_sym_7039 p, fun i => ha i p, ?_, fun T hT => ?_⟩
  · obtain ⟨T, hT, hT'⟩ := (hsep.and
      ((aux_decl_332 (u p).2).finite_setOfPred_isRoot (poly_of_complex_lem_3 _).ne_zero).compl_mem_cofinite).exists
    refine ⟨T, ?_⟩
    rw [eval₂_mul, ← eval_map (p := D), hD]
    exact mul_ne_zero ((h_step_42058 T).2 hT) hT'
  · rw [eval₂_mul, mul_ne_zero_iff, h_step_42058] at hT
    refine ⟨hT.1, fun i => ?_⟩
    obtain ⟨-, h0, hw⟩ := hQ i (aux_sym_636 S p) (φ p) (f p) (fun _ => a i p) (u p) rfl rfl (fun _ => hlift i p) (aux_sym_7039 p) T hT.1
    rw [eval₂_mul]
    refine ⟨mul_ne_zero h0 hT.2, fun w hw' => ?_⟩
    rw [← hw w hw', mul_div_mul_left _ _ h0, eval_map]

end aux_sym_5167.aux_sym_7962.aux_sym_3661
