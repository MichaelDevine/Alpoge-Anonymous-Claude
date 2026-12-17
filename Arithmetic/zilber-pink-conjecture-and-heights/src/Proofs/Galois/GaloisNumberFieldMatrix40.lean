module
public import Proofs.Galois.GaloisNumberFieldMatrix37
public import Proofs.Galois.GaloisNumberFieldMatrixLe20
public import Proofs.Galois.GaloisNumberFieldMatrixEq25
public import Proofs.Galois.GaloisNumberFieldPlace10
public import Proofs.Matrix.MatrixSubmoduleEnnrealEq13
public import Proofs.Polynomial.PolyFinrankIdealEq
public import Proofs.Galois.GaloisNumberFieldMatrix44

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field.GaloisNumberFieldNs112
open aux_sym_4249 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : aux_sym_360 L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (aux_sym_10660 : AuxNs521 (h.A.pl p.1.P).T h.ω p.1.P p.1.aux_decl_50 u f)

theorem of_matrix_ideal_lem_2 (ε : ℕ → 𝓞 L) (hε : idealDef_36 p.1.P ε) (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ p.1.aux_decl_50 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal (𝓞 L)), h_step_53303.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_step_53303 → h_step_53303 ≠ p.1.aux_decl_50 →
      ε N ∈ h_step_53303 ^ N)
    (hu : auxDef_8472 (h.A.pl p.1.P).T h.ω ε u) (hu' : auxDef_8472 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.aux_decl_50) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    aux_sym_3844.aux_sym_6360 (M := (h.A.res p.1.P).M) ((h.ringHomDef_154 p.1.ι S).map (t.map p.1.ι)) =
      aux_sym_10660.T'.aux_sym_332 (aux_sym_10660.iso κ' (((aux_sym_10660.iso κ).symm (h.auxDef_1904 p aux_sym_10660 S)).map t)) := by
  classical
  have hfin : Finite (𝓞 L →+* aux_sym_7243 p.1.P) := by
    apply Nat.finite_of_card_ne_zero
    rw [finrank_ring_hom_eq_lem_6 (L := L) (p.1.P : ℕ) p.2]
    exact Module.finrank_pos.ne'
  letI : Fintype (𝓞 L →+* aux_sym_7243 p.1.P) := Fintype.ofFinite _
  have hsum := h.sum_mem_of_matrix_ring_hom_lem p.2 Finset.univ (fun ι => Finset.mem_univ ι) (ε 1 • t) S
  have hres := aux_sym_9833.eq_of_matrix_lem_392 (A := h.A) p.1.P (aux_decl_305 h.ω (ε 1 • t)) (h.e κ S)
  have h_step_36098 := aux_sym_9833.Field.GaloisNumberFieldNs122.of_matrix_ideal_lem h p aux_sym_10660 ε hε aux_sym_3785 hε0 hu hu' hcard t S
  have h_step_12338 : ∀ ι : 𝓞 L →+* aux_sym_7243 p.1.P,
      aux_sym_3844.aux_sym_6360 (M := (h.A.res p.1.P).M) ((h.ringHomDef_154 ι S).map ((ε 1 • t).map ι)) =
        if RingHom.ker ι = RingHom.ker p.1.ι then
          aux_sym_3844.aux_sym_6360 (M := (h.A.res p.1.P).M) ((h.ringHomDef_154 ι S).map (t.map ι)) else 0 := by
    intro ι
    split_ifs with hk
    · have aux_sym_3753 : ι (ε 1) = 1 := by
        have h1 : ε 1 - 1 ∈ RingHom.ker ι := by
          rw [hk]
          have h2 := aux_sym_3785 1
          rw [pow_one] at h2
          exact h2
        rwa [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h1
      have hm : (ε 1 • t).map ι = t.map ι := by
        ext i j
        simp [Matrix.map_apply, Matrix.smul_apply, aux_sym_3753]
      rw [hm]
    · have aux_sym_6647 : ι (ε 1) = 0 := by
        have h0 := hε0 1 (RingHom.ker ι) (RingHom.ker_isPrime ι) (ring_hom_mem_lem_6 ι) hk
        rwa [pow_one, RingHom.mem_ker] at h0
      have hm : (ε 1 • t).map ι = 0 := by
        ext i j
        simp [Matrix.map_apply, Matrix.smul_apply, aux_sym_6647]
      rw [hm, AuxStruct26.Sub.matrix_eq_lem_244]
      exact aux_sym_3844.aux_eq_zero_lem_1398
  have h_step_9405 := aux_sym_9833.Field.PolyFinrankNs2.ring_hom_sum_eq_of_finset_lem Finset.univ (fun ι => Finset.mem_univ ι) p.1.ι hcard
    (fun ι => aux_sym_3844.aux_sym_6360 (M := (h.A.res p.1.P).M) ((h.ringHomDef_154 ι S).map (t.map ι)))
    (fun ι₁ ι₂ h12 => h.of_matrix_ring_hom_lem_5 ι₁ ι₂ h12 t S)
  rw [Finset.sum_filter] at h_step_9405
  simp_rw [← h_step_12338] at h_step_9405
  have h_step_2030 : (f : ℝ) * aux_sym_3844.aux_sym_6360 (M := (h.A.res p.1.P).M) ((h.ringHomDef_154 p.1.ι S).map (t.map p.1.ι)) =
      (f : ℝ) * aux_sym_10660.T'.aux_sym_332 (aux_sym_10660.iso κ' (((aux_sym_10660.iso κ).symm (h.auxDef_1904 p aux_sym_10660 S)).map t)) := by
    rw [← h_step_9405, hsum, ← h_step_36098]
    exact hres
  have hf : (f : ℝ) ≠ 0 := by
    intro aux_sym_706
    have h_step_14599 : f = 0 := by exact_mod_cast aux_sym_706
    rw [h_step_14599, pow_zero] at hcard
    have hsub := (Nat.card_eq_one_iff_unique.mp hcard).1
    rw [Ideal.Quotient.subsingleton_iff] at hsub
    have h1 : (1 : 𝓞 L) ∈ p.1.aux_decl_50 := hsub ▸ Submodule.mem_top
    simp [Pair.aux_decl_50, RingHom.mem_ker] at h1
  exact mul_left_cancel₀ hf h_step_2030

end aux_sym_9833.Field.GaloisNumberFieldNs112
