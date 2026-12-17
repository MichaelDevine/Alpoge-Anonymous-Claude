module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyDefs
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq12
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq15
import Proofs.Polynomial.PolyRingHomSubringLt
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace81
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation28
import Proofs.NumberField.NumberFieldPlaceFinrankIff4

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {hT : AuxStruct81} {s : AuxNs1294} {d : ℕ}

structure AuxNs1363.AuxNs3658 {F K κ : Type} [Field F] [Field K] [Algebra F K] [Fintype κ] {N : ℕ}
    (t : AuxNs1363 κ N F) (η : Frame F K) (u : κ → K) : Prop where
  eqn : ∀ c, t.χ c = η.polyFinsetCoeffDef (u c)
  trace : ∀ γ, t.τ γ = η.polyTraceDef (∏ c, u c ^ (γ c : ℕ))

theorem AuxNs1083.aux_eq_lem_7793 {Ω φ : Type} (V : AuxNs1083 hT s d Ω) {b : AuxNs1848 s V.AuxNs109}
    (hb : ∀ o, (V.C o).AuxNs1843 (V.f o) (b.ringHomDef_94 (V.aux_sym_42 o))) (sc : φ → auxDef_12251 s.σ.g → V.AuxNs109) :
    ∃ t : aux_sym_10522 s φ V.AuxNs109, t.scale = sc ∧
      (∀ o (c : AuxStruct161 s φ), (t.ringHomDef_94 (V.aux_sym_42 o)).AuxNs5487 c (b.ringHomDef_94 (V.aux_sym_42 o))) ∧
      ∀ o f η, ((t.ringHomDef_94 (V.aux_sym_42 o)).table f η).AuxNs3658 ((V.C o).aux_sym_288 η)
        fun c => V.aux_sym_42 o (sc f c) • (V.C o).aux_decl_524 (V.f o) η c := by
  have h_step_30018 : b.AuxNs5487 :=
    AuxNs1848.AuxNs5487.of_ring_hom_lem_44 AuxNs2579.ring_hom_lem_12 fun o => (hb o).aux_sym_4513
  have hn : 0 < s.σ.auxDef_1669 := by have := s.σ.aux_le_lem_2594; omega
  have key := fun (f : φ) (η : s.auxDef_1933) =>
    prod_eq_lem_118 (F := fun o => (V.X o).F) (K := fun o => (V.X o).K) (J := V.J)
      (x := fun o => (V.C o).aux_sym_10431 (s.auxDef_10157 η)) (y := fun o => (V.C o).aux_sym_2797 (s.auxDef_10157 η))
      (η := fun o => (V.C o).aux_sym_288 η) (D := (8 * s.σ.auxDef_1669 + 2) * s.aux_decl_836) s.auxDef_3911 hn
      (s.aux_lt_lem_867 η) (AuxNs1848.aux_lem_11303 h_step_30018.branch (sc f) η)
      (fun o => by rw [← AuxNs1848.aux_eq_lem_13408]; exact (hb o).aux_lem_11925 _ η)
      (fun o => by rw [← AuxNs1848.aux_eq_lem_13408]; exact (hb o).aux_ne_zero_lem_6 _ η)
      (fun o => by rw [← AuxNs1848.aux_eq_lem_13408]; exact ((hb o).aux_lem_7182 _ η).symm)
      (fun o c => by
        rw [← AuxNs1848.aux_eq_lem_13408, (hb o).aux_sym_2154]
        exact ((V.C o).aux_lem_7610 (fun i => (V.bounded i).mem o) η c).smul _)
  choose tb aux_sym_8993 using key
  refine ⟨⟨sc, tb⟩, rfl, fun o c f η _ => ?_, fun o f η => ⟨fun c => ?_, fun γ => ?_⟩⟩
  · change ((tb f η).ringHomDef_94 (V.aux_sym_42 o)).AuxNs545
      ((b.ringHomDef_94 (V.aux_sym_42 o)).aux_sym_288 (fun i => V.aux_sym_42 o (sc f i)) η) _ _
    rw [AuxNs1848.aux_eq_lem_13408]
    exact (aux_sym_8993 f η o).1
  · change ((tb f η).ringHomDef_94 (V.aux_sym_42 o)).χ c = _
    rw [(aux_sym_8993 f η o).2.1 c, ← AuxNs1848.aux_eq_lem_13408, (hb o).aux_sym_2154]
  · change ((tb f η).ringHomDef_94 (V.aux_sym_42 o)).τ γ = _
    rw [(aux_sym_8993 f η o).2.2 γ, ← AuxNs1848.aux_eq_lem_13408]
    simp only [(hb o).aux_sym_2154]

variable {F K κ : Type} [Field F] [NumberField F] [Field K] [Algebra F K] [Fintype κ] {N : ℕ} {t : AuxNs1363 κ N F}
  {η : Frame F K} {u : κ → K}

theorem AuxNs1363.AuxNs3658.aux_lem_507 (h : t.AuxNs3658 η u) {l : HeightOneSpectrum (𝓞 F)}
    (hu : ∀ c, u c ∈ η.aux_decl_438 l) : ∀ z ∈ t.aux_decl_325, FinitePlace.mk l z ≤ 1 := by
  rintro z (hz | hz)
  · obtain ⟨c, aux_sym_9412, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.eqn c]
    exact (aux_sym_6478 l _).2 (Frame.coeff_lem_76 (hu c) aux_sym_9412.2 aux_sym_9412.1)
  · obtain ⟨γ, i, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.trace γ]
    exact (aux_sym_6478 l _).2
      (Frame.aux_lem_28610 (prod_mem fun c _ => pow_mem (hu c) _) i)

theorem AuxNs1363.AuxNs3658.card_le_of_place_lem (h : t.AuxNs3658 η u) {v : InfinitePlace F} {B D n : ℕ}
    (hD : ∀ c, η.AuxNs314 D (u c)) (hn : η.aux_sym_327 ≤ n) (hB : n * D ≤ B) (hB' : Fintype.card κ * N * D ≤ B) {M : ℝ}
    (hM : 1 ≤ M) (hu : ∀ c, η.aux_sym_109 v B (u c) ≤ M) :
    ∀ z ∈ t.aux_decl_325, v z ≤ normFinsetCoeffDef B * 2 ^ n * M ^ (n + Fintype.card κ * N) := by
  have hC : (0 : ℝ) ≤ normFinsetCoeffDef B := zero_le_one.trans (aux_le_lem_6199 B)
  rintro z (hz | hz)
  · obtain ⟨c, aux_sym_9412, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.eqn c]
    refine ((hD c).coeff_le_lem_32 ((Nat.mul_le_mul_right D hn).trans hB) aux_sym_9412.1 aux_sym_9412.2).trans ?_
    have h1 : max 1 (η.aux_sym_109 v B (u c)) ≤ M := max_le hM (hu c)
    have h2 : max 1 (η.aux_sym_109 v B (u c)) ^ η.aux_sym_327 ≤ M ^ (n + Fintype.card κ * N) :=
      (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) h1 _).trans (pow_le_pow_right₀ hM (by omega))
    have h3 : (2 : ℝ) ^ η.aux_sym_327 ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
    gcongr
  · obtain ⟨γ, i, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.trace γ]
    have hsum : ∑ c, (γ c : ℕ) ≤ Fintype.card κ * N := by
      calc ∑ c, (γ c : ℕ) ≤ ∑ _c : κ, N := Finset.sum_le_sum fun c _ => (γ c).isLt.le
        _ = Fintype.card κ * N := by simp
    have hb : η.AuxNs314 B (∏ c, u c ^ (γ c : ℕ)) :=
      (Frame.sum_prod_lem_13 hD _).mono ((Nat.mul_le_mul_right D hsum).trans hB')
    have hs : η.aux_sym_109 v B (∏ c, u c ^ (γ c : ℕ)) ≤ M ^ (n + Fintype.card κ * N) := by
      refine (Frame.prod_le_of_finset_lem_9 _ _).trans ?_
      simp only [Frame.aux_eq_lem_7836]
      calc ∏ c, η.aux_sym_109 v B (u c) ^ (γ c : ℕ) ≤ ∏ c, M ^ (γ c : ℕ) := by
            gcongr
            all_goals first | exact hu _ | exact Frame.aux_le_lem_63 (η := η) (v := v) (B := B) _ |
              exact fun c _ => pow_nonneg (Frame.aux_le_lem_63 (η := η) (v := v) (B := B) _) _
        _ = M ^ (∑ c, (γ c : ℕ)) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ M ^ (n + Fintype.card κ * N) := pow_le_pow_right₀ hM (by omega)
    have aux_sym_8921 : (η.aux_sym_327 : ℝ) ≤ 2 ^ n := by exact_mod_cast hn.trans Nat.lt_two_pow_self.le
    refine (hb.coeff_le_lem_31 i).trans ?_
    gcongr
    exact Frame.aux_le_lem_63 _

end aux_sym_5167.aux_sym_3096
