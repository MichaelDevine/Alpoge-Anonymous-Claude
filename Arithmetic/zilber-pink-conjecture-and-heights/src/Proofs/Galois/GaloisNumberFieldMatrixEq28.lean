module
public import Proofs.Galois.GaloisNumberFieldMatrix37
public import Proofs.Galois.GaloisNumberFieldMatrixEq25
public import Proofs.Galois.GaloisNumberFieldIdealDefs2
public import Proofs.Galois.GaloisNumberFieldMatrix40
public import Proofs.Matrix.MatrixTendstoNhdsNe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : aux_sym_360 L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (aux_sym_10660 : AuxNs521 (h.A.pl p.1.P).T h.ω p.1.P p.1.aux_decl_50 u f)

theorem aux_eq_lem_16001 {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    aux_sym_3844.aux_sym_6360 (M := (h.A.res p.1.P).M) (h.ringHomDef_154 p.1.ι S) = aux_sym_3844.aux_sym_6360 S := by
  haveI : p.1.aux_decl_50.IsPrime := RingHom.ker_isPrime p.1.ι
  obtain ⟨d⟩ := AuxNs610.aux_nonempty_lem h p.2 p.1.aux_decl_50 (ring_hom_mem_lem_6 p.1.ι)
  have e1 := GaloisNumberFieldNs112.of_matrix_ideal_lem_2 h p d.aux_sym_10660 d.ε d.hε d.aux_sym_3785 d.hε0 d.hu d.hu' d.hcard
    (1 : Matrix κ κ (𝓞 L)) S
  rw [Matrix.map_one _ (map_zero _) (map_one _), AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_78,
    OrderIso.apply_symm_apply] at e1
  rw [e1]
  exact (h.eq_of_ideal_card_lem_5 p d.aux_sym_10660 d.ε d.hε d.aux_sym_3785 d.hε0 d.hu d.hu' d.hcard S).2

theorem of_matrix_ideal_lem_4 (ε : ℕ → 𝓞 L) (hε : idealDef_36 p.1.P ε) (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ p.1.aux_decl_50 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal (𝓞 L)), h_step_53303.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_step_53303 → h_step_53303 ≠ p.1.aux_decl_50 →
      ε N ∈ h_step_53303 ^ N)
    (hu : auxDef_8472 (h.A.pl p.1.P).T h.ω ε u) (hu' : auxDef_8472 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.aux_decl_50) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    aux_sym_3844.aux_sym_6360 (M := (h.A.res p.1.P).M) ((h.ringHomDef_154 p.1.ι S).map (t.map p.1.ι)) =
      aux_sym_10660.T'.aux_sym_332 (aux_sym_10660.iso κ' (((aux_sym_10660.iso κ).symm (h.auxDef_1904 p aux_sym_10660 S)).map t)) := by
  exact GaloisNumberFieldNs112.of_matrix_ideal_lem_2 h p aux_sym_10660 ε hε aux_sym_3785 hε0 hu hu' hcard t S

theorem le_of_matrix_ideal_lem (ε : ℕ → 𝓞 L) (hε : idealDef_36 p.1.P ε) (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ p.1.aux_decl_50 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal (𝓞 L)), h_step_53303.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_step_53303 → h_step_53303 ≠ p.1.aux_decl_50 →
      ε N ∈ h_step_53303 ^ N)
    (hu : auxDef_8472 (h.A.pl p.1.P).T h.ω ε u) (hu' : auxDef_8472 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.aux_decl_50) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.A.res p.1.P).M.rel (h.ringHomDef_154 p.1.ι (S.map (toF t))) ((h.ringHomDef_154 p.1.ι S).map (t.map p.1.ι)) ≤
      aux_sym_10660.T'.rel (h.auxDef_1904 p aux_sym_10660 (S.map (toF t))) (aux_sym_10660.iso κ' (((aux_sym_10660.iso κ).symm (h.auxDef_1904 p aux_sym_10660 S)).map t)) := by
  set Y := h.ringHomDef_154 p.1.ι (S.map (toF t)) with h_step_47949
  set Z := (h.ringHomDef_154 p.1.ι S).map (t.map p.1.ι) with h_step_28647
  set B' := h.auxDef_1904 p aux_sym_10660 (S.map (toF t)) with hB'
  set X := aux_sym_10660.iso κ' (((aux_sym_10660.iso κ).symm (h.auxDef_1904 p aux_sym_10660 S)).map t) with h_step_47152
  have h_step_36932 : Z ≤ Y := h.le_of_matrix_lem_157 p.1.ι p.2 t S
  have aux_sym_1264 := (h.A.res p.1.P).M.rel_add (bot_le : (⊥ : (h.A.res p.1.P).M.toAuxStruct26.Sub κ') ≤ Z) h_step_36932
  have h_step_27114 : (h.A.res p.1.P).M.rel Y Z ≠ ⊤ := aux_sym_3844.aux_ne_lem_71 Y Z
  have h_step_10056 : (h.A.res p.1.P).M.rel Z ⊥ ≠ ⊤ := aux_sym_3844.aux_ne_lem_71 Z ⊥
  have h_step_5897 : aux_sym_3844.aux_sym_6360 (M := (h.A.res p.1.P).M) Y = ((h.A.res p.1.P).M.rel Y Z).toReal +
      aux_sym_3844.aux_sym_6360 (M := (h.A.res p.1.P).M) Z := by
    change ((h.A.res p.1.P).M.rel Y ⊥).toReal = _ + ((h.A.res p.1.P).M.rel Z ⊥).toReal
    rw [aux_sym_1264, ENNReal.toReal_add h_step_27114 h_step_10056]
  have hY : aux_sym_3844.aux_sym_6360 (M := (h.A.res p.1.P).M) Y = aux_sym_10660.T'.aux_sym_332 B' := by
    rw [h_step_47949, h.aux_eq_lem_16001 p (S.map (toF t))]
    exact (h.eq_of_ideal_card_lem_5 p aux_sym_10660 ε hε aux_sym_3785 hε0 hu hu' hcard (S.map (toF t))).2.symm
  have aux_sym_5944 : aux_sym_3844.aux_sym_6360 (M := (h.A.res p.1.P).M) Z = aux_sym_10660.T'.aux_sym_332 X :=
    GaloisNumberFieldNs112.of_matrix_ideal_lem_2 h p aux_sym_10660 ε hε aux_sym_3785 hε0 hu hu' hcard t S
  have hXC : X ∈ aux_sym_10660.T'.C κ' := aux_sym_10660.matrix_fld_21 t _ (h.eq_of_ideal_card_lem_5 p aux_sym_10660 ε hε aux_sym_3785 hε0 hu hu' hcard S).1.1
  have hcf : aux_sym_10660.T'.rel X (aux_sym_10660.T'.aux_sym_9569 1 (aux_sym_10660.T'.o.pow κ')) ≠ ⊤ := AuxNs5586.aux_ne_lem_109 hXC 1
  have h_step_35581 := AuxStruct318.aux_le_lem_7259 _ B' X (aux_sym_10660.T'.aux_sym_9569 1 (aux_sym_10660.T'.o.pow κ'))
  by_cases hb : aux_sym_10660.T'.rel B' X = ⊤
  · rw [hb]; exact le_top
  rw [← ENNReal.toReal_le_toReal h_step_27114 hb]
  have h1 : aux_sym_10660.T'.aux_sym_332 B' ≤ (aux_sym_10660.T'.rel B' X).toReal + aux_sym_10660.T'.aux_sym_332 X := by
    unfold aux_sym_223.aux_sym_332
    rw [← ENNReal.toReal_add hb hcf]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, hcf⟩) h_step_35581
  linarith

theorem eq_of_ring_hom_lem_191 {P : Nat.Primes} (ι : 𝓞 L →+* aux_sym_7243 P) {κ : Type} [Fintype κ] (i₁ i₂ : DecidableEq κ)
    (S : h.W.M.Sub κ) : (letI := i₁; h.ringHomDef_154 ι S) = (letI := i₂; h.ringHomDef_154 ι S) := by
  cases Subsingleton.elim i₁ i₂
  rfl

def aux_decl_974 (ε : ℕ → 𝓞 L) (hε : idealDef_36 p.1.P ε) (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ p.1.aux_decl_50 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal (𝓞 L)), h_step_53303.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_step_53303 → h_step_53303 ≠ p.1.aux_decl_50 →
      ε N ∈ h_step_53303 ^ N)
    (hu : auxDef_8472 (h.A.pl p.1.P).T h.ω ε u) (hu' : auxDef_8472 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.aux_decl_50) = (p.1.P : ℕ) ^ f) : aux_sym_5890 (h.auxDef_5939 p aux_sym_10660 ε hε aux_sym_3785 hε0 hu hu' hcard) p.1.ι (h.A.res p.1.P).M where
  ker := rfl
  fld_2877 := (h.A.res p.1.P).mass
  red {κ} _ := by
    classical
    exact ⟨h.ringHomDef_154 p.1.ι, fun _ _ hS => h.aux_le_lem_2902 p.1.ι hS⟩
  aux_sym_9838 S := by
    classical
    exact h.aux_eq_lem_16001 p S
  aux_sym_8649 := (h.eq_of_ring_hom_lem_191 p.1.ι _ _ ⊤).trans (h.aux_eq_lem_1479 p.1.ι)
  aux_sym_1430 S S' := by
    classical
    exact (h.eq_of_ring_hom_lem_191 p.1.ι _ _ _).trans (h.aux_eq_lem_5815 p.1.ι p.2 S S')
  aux_sym_8319 t S := by
    classical
    exact h.le_of_matrix_lem_157 p.1.ι p.2 t S
  matrix_fld_20 t S := by
    classical
    exact h.le_of_matrix_ideal_lem p aux_sym_10660 ε hε aux_sym_3785 hε0 hu hu' hcard t S
  matrix_fld_26 t S := by
    classical
    exact h.of_matrix_ideal_lem_4 p aux_sym_10660 ε hε aux_sym_3785 hε0 hu hu' hcard t S

end Ext

end aux_sym_9833.Field
