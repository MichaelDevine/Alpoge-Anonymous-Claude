module
public import Proofs.Galois.GaloisNumberFieldMatrix28
public import Proofs.Galois.GaloisNumberFieldSubmoduleNeZero2
public import Proofs.Galois.GaloisNumberFieldMatrix29

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

variable (p : aux_sym_360 L) {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (aux_sym_10660 : AuxNs521 (h.A.pl p.1.P).T h.ω p.1.P p.1.aux_decl_50 u f)

def auxDef_1904 {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) : aux_sym_10660.T'.Sub κ :=
  aux_sym_10660.auxDef_13705 ((h.A.aux_sym_2528 p.1.P (h.e κ S)) ⊓ u κ)

theorem aux_eq_lem_7622 {ε : ℕ → 𝓞 L} (hε : idealDef_36 p.1.P ε) (hu : auxDef_8472 (h.A.pl p.1.P).T h.ω ε u)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    aux_sym_10660.J κ (h.auxDef_1904 p aux_sym_10660 S) = h.A.aux_sym_2528 p.1.P (h.e κ S) ⊓ u κ :=
  aux_sym_10660.aux_eq_lem_4761 (aux_lem_28661 (h.aux_lem_20121 _ S) (aux_lem_30762 _ _ (h.aux_lem_16573 _) hε hu).2)

theorem aux_mem_lem_472 {ε : ℕ → 𝓞 L} (hε : idealDef_36 p.1.P ε) (hu : auxDef_8472 (h.A.pl p.1.P).T h.ω ε u)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) : h.auxDef_1904 p aux_sym_10660 S ∈ aux_sym_10660.T'.C κ := by
  rw [aux_sym_10660.aux_sym_10279, h.aux_eq_lem_7622 p aux_sym_10660 hε hu S]
  refine ⟨((h.A.pl p.1.P).T.C (κ × h.D)).inf_mem (h.A.fld_288 _ _).1.1 (hu κ).1, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with φ hφ
  refine ((h.A.pl p.1.P).T.aux_sym_7315 ?_).symm
  calc h.A.aux_sym_2528 p.1.P (h.e κ S) ⊓ u κ ≤ u κ := inf_le_right
    _ = (h.A.pl p.1.P).T.aux_sym_9569 0 (u κ) := (aux_sym_223.aux_eq_lem_845 (T := (h.A.pl p.1.P).T) (hu κ).1).symm
    _ ≤ (h.A.pl p.1.P).T.aux_sym_9569 (-φ) (u κ) := aux_sym_223.aux_sym_9837 (T := (h.A.pl p.1.P).T) (by linarith) (hu κ).1

theorem eq_of_ideal_card_lem_3 (ε : ℕ → 𝓞 L) (hε : idealDef_36 p.1.P ε) (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ p.1.aux_decl_50 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal (𝓞 L)), h_step_53303.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_step_53303 → h_step_53303 ≠ p.1.aux_decl_50 →
      ε N ∈ h_step_53303 ^ N)
    (hu : auxDef_8472 (h.A.pl p.1.P).T h.ω ε u) (hu' : auxDef_8472 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.aux_decl_50) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    aux_sym_10660.J κ (h.auxDef_1904 p aux_sym_10660 S) = h.A.aux_sym_2528 p.1.P (h.e κ S) ⊓ u κ := by
  classical
  exact h.aux_eq_lem_7622 p aux_sym_10660 hε hu S

theorem mono_of_ideal_card_lem (ε : ℕ → 𝓞 L) (hε : idealDef_36 p.1.P ε) (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ p.1.aux_decl_50 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal (𝓞 L)), h_step_53303.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_step_53303 → h_step_53303 ≠ p.1.aux_decl_50 →
      ε N ∈ h_step_53303 ^ N)
    (hu : auxDef_8472 (h.A.pl p.1.P).T h.ω ε u) (hu' : auxDef_8472 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.aux_decl_50) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] : Monotone (h.auxDef_1904 p aux_sym_10660 (κ := κ)) := by
  classical
  intro S S' h_step_28015
  apply (aux_sym_10660.J κ).le_iff_le.1
  rw [h.aux_eq_lem_7622 p aux_sym_10660 hε hu, h.aux_eq_lem_7622 p aux_sym_10660 hε hu]
  exact inf_le_inf_right _ ((h.A.aux_sym_2528 _).monotone (OrderHomClass.mono _ h_step_28015))

theorem eq_of_ideal_card_lem_5 (ε : ℕ → 𝓞 L) (hε : idealDef_36 p.1.P ε) (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ p.1.aux_decl_50 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal (𝓞 L)), h_step_53303.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_step_53303 → h_step_53303 ≠ p.1.aux_decl_50 →
      ε N ∈ h_step_53303 ^ N)
    (hu : auxDef_8472 (h.A.pl p.1.P).T h.ω ε u) (hu' : auxDef_8472 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.aux_decl_50) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    aux_sym_10660.T'.AuxNs94 (h.auxDef_1904 p aux_sym_10660 S) ∧ aux_sym_10660.T'.aux_sym_332 (h.auxDef_1904 p aux_sym_10660 S) = aux_sym_3844.aux_sym_6360 S := by
  classical
  have hT : (h.A.pl p.1.P).T.AuxNs4 p.1.P := h.aux_lem_16573 p.1.P
  have hm := h.aux_mem_lem_472 p aux_sym_10660 hε hu S
  have aux_sym_10764 : (h.A.pl p.1.P).T.AuxNs94 (u κ) := (aux_lem_30762 (h.A.pl p.1.P).T h.ω hT hε hu).1
  have hB := (h.A.fld_288 p.1.P (h.e κ S)).1
  have h_step_53770 : (h.A.pl p.1.P).T.AuxNs94 (h.A.aux_sym_2528 p.1.P (h.e κ S) ⊓ u κ) := hB.aux_decl_208 aux_sym_10764
  have hY : aux_sym_10660.T'.AuxNs94 (h.auxDef_1904 p aux_sym_10660 S) := by
    refine ⟨hm, ?_, fun r hr => ?_⟩
    · apply (aux_sym_10660.J κ).le_iff_le.1
      rw [h.aux_eq_lem_7622 p aux_sym_10660 hε hu, aux_sym_10660.fld_102]
      exact inf_le_right
    · apply (aux_sym_10660.J κ).injective
      rw [aux_sym_10660.aux_eq_lem_5474, aux_sym_10660.aux_sym_8449 r _ hm, aux_sym_10660.aux_sym_8449 r _ (aux_sym_223.aux_mem_lem_2553 (T := aux_sym_10660.T') (ι := κ)), aux_sym_10660.fld_102,
        h.aux_eq_lem_7622 p aux_sym_10660 hε hu, ← aux_sym_10764.2.2 r hr, ← inf_assoc, inf_right_idem, h_step_53770.2.2 r hr]
  refine ⟨hY, ?_⟩
  have hf : f ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hcard
    have hsub : Subsingleton (𝓞 L ⧸ p.1.aux_decl_50) := (Nat.card_eq_one_iff_unique.1 hcard).1
    have h1 : (1 : 𝓞 L) ∈ p.1.aux_decl_50 := (Ideal.Quotient.subsingleton_iff.1 hsub) ▸ Submodule.mem_top
    change (1 : 𝓞 L) ∈ RingHom.ker p.1.ι at h1
    exact one_ne_zero ((map_one p.1.ι).symm.trans (RingHom.mem_ker.1 h1))
  have hlg : 0 ≤ aux_sym_3844.aux_sym_6360 S := by
    have := aux_sym_3844.aux_sym_4351.monotone (bot_le : (⊥ : h.W.M.Sub κ) ≤ S)
    rwa [aux_sym_3844.aux_eq_zero_lem_1398] at this
  have hrel := aux_sym_10660.ennreal_nnreal_fld (h.auxDef_1904 p aux_sym_10660 S) (aux_sym_10660.T'.aux_sym_9569 1 (aux_sym_10660.T'.o.pow κ))
  rw [h.aux_eq_lem_7622 p aux_sym_10660 hε hu, aux_sym_10660.aux_sym_8449 1 _ (aux_sym_223.aux_mem_lem_2553 (T := aux_sym_10660.T') (ι := κ)), aux_sym_10660.fld_102,
    GaloisNumberFieldNs16.ennreal_of_ideal_card_lem h p aux_sym_10660 ε hε aux_sym_3785 hε0 hu hu' hcard S,
    ENNReal.ofReal_mul (Nat.cast_nonneg f), ENNReal.ofReal_natCast] at hrel
  have aux_sym_706 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf
  have hY' := (ENNReal.mul_right_inj aux_sym_706 (ENNReal.natCast_ne_top f)).1 hrel
  show (aux_sym_10660.T'.rel (h.auxDef_1904 p aux_sym_10660 S) (aux_sym_10660.T'.aux_sym_9569 1 (aux_sym_10660.T'.o.pow κ))).toReal = aux_sym_3844.aux_sym_6360 S
  rw [← hY', ENNReal.toReal_ofReal hlg]

theorem of_matrix_ideal_lem_3 (ε : ℕ → 𝓞 L) (hε : idealDef_36 p.1.P ε) (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ p.1.aux_decl_50 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal (𝓞 L)), h_step_53303.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_step_53303 → h_step_53303 ≠ p.1.aux_decl_50 →
      ε N ∈ h_step_53303 ^ N)
    (hu : auxDef_8472 (h.A.pl p.1.P).T h.ω ε u) (hu' : auxDef_8472 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.aux_decl_50) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ)
    (S' : h.W.M.Sub κ') :
    h.auxDef_1904 p aux_sym_10660 (S ⊓ S'.aux_sym_254 (toF t)) =
      h.auxDef_1904 p aux_sym_10660 S ⊓ aux_sym_10660.iso κ (((aux_sym_10660.iso κ').symm (h.auxDef_1904 p aux_sym_10660 S')).aux_sym_254 t) := by
  classical
  apply (aux_sym_10660.J κ).injective
  rw [aux_sym_10660.aux_eq_lem_5474, aux_sym_10660.matrix_fld_9, h.aux_eq_lem_7622 p aux_sym_10660 hε hu, h.aux_eq_lem_7622 p aux_sym_10660 hε hu, h.aux_eq_lem_7622 p aux_sym_10660 hε hu,
    map_inf, h.eq_of_matrix_lem_52, h.A.aux_sym_4424]
  unfold matrixDef_54
  rw [AuxStruct26.Sub.eq_of_matrix_lem_9]
  have huc : u κ ≤ (u κ').aux_sym_254 (aux_decl_305 h.ω t) :=
    AuxStruct26.Sub.iff_of_matrix_lem_7.1 (le_of_matrix_lem_93 _ _ (h.aux_lem_16573 _) hε hu t)
  exact le_antisymm
    (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
      (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans huc)))
    (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right))

theorem eq_of_ideal_card_lem (ε : ℕ → 𝓞 L) (hε : idealDef_36 p.1.P ε) (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ p.1.aux_decl_50 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal (𝓞 L)), h_step_53303.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_step_53303 → h_step_53303 ≠ p.1.aux_decl_50 →
      ε N ∈ h_step_53303 ^ N)
    (hu : auxDef_8472 (h.A.pl p.1.P).T h.ω ε u) (hu' : auxDef_8472 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.aux_decl_50) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.auxDef_1904 p aux_sym_10660 (S.aux_sym_6126 S' : h.W.M.Sub (κ ⊕ κ')) = (h.auxDef_1904 p aux_sym_10660 S).aux_sym_6126 (h.auxDef_1904 p aux_sym_10660 S') := by
  classical
  have htop : h.auxDef_1904 p aux_sym_10660 (⊤ : h.W.M.Sub (κ ⊕ κ')) = aux_sym_10660.T'.o.pow (κ ⊕ κ') := by
    apply (aux_sym_10660.J _).injective
    rw [h.aux_eq_lem_7622 p aux_sym_10660 hε hu, aux_sym_10660.fld_102, map_top, h.A.aux_eq_lem_9487]
    exact inf_eq_right.2 (aux_lem_30762 (h.A.pl p.1.P).T h.ω (h.aux_lem_16573 p.1.P) hε hu).1.2.1
  have hsplit : (S.aux_sym_6126 S' : h.W.M.Sub (κ ⊕ κ')) =
      ⊤ ⊓ S.aux_sym_254 (toF (aux_sym_10991 (𝓞 L) (Sum.inl : κ → κ ⊕ κ'))) ⊓
        S'.aux_sym_254 (toF (aux_sym_10991 (𝓞 L) (Sum.inr : κ' → κ ⊕ κ'))) := by
    rw [top_inf_eq, AuxStruct26.Sub.aux_eq_lem_12568, toF, toF, aux_sym_10754, aux_sym_10754]
  have hc1 : aux_sym_10660.iso (κ ⊕ κ') (((aux_sym_10660.iso κ).symm (h.auxDef_1904 p aux_sym_10660 S)).aux_sym_254 (aux_sym_10991 (𝓞 L) (Sum.inl : κ → κ ⊕ κ'))) =
      (h.auxDef_1904 p aux_sym_10660 S).aux_sym_254 (aux_sym_10991 ℤ (Sum.inl : κ → κ ⊕ κ')) := by
    rw [← aux_sym_10754 (Int.castRingHom (𝓞 L)), ← toAuxStruct4, aux_sym_10660.matrix_fld_19, OrderIso.apply_symm_apply]
  have aux_sym_514 : aux_sym_10660.iso (κ ⊕ κ') (((aux_sym_10660.iso κ').symm (h.auxDef_1904 p aux_sym_10660 S')).aux_sym_254 (aux_sym_10991 (𝓞 L) (Sum.inr : κ' → κ ⊕ κ'))) =
      (h.auxDef_1904 p aux_sym_10660 S').aux_sym_254 (aux_sym_10991 ℤ (Sum.inr : κ' → κ ⊕ κ')) := by
    rw [← aux_sym_10754 (Int.castRingHom (𝓞 L)), ← toAuxStruct4, aux_sym_10660.matrix_fld_19, OrderIso.apply_symm_apply]
  have hpo := ((h.eq_of_ideal_card_lem_5 p aux_sym_10660 ε hε aux_sym_3785 hε0 hu hu' hcard S).1.aux_sym_6126
    (h.eq_of_ideal_card_lem_5 p aux_sym_10660 ε hε aux_sym_3785 hε0 hu hu' hcard S').1).1
  rw [hsplit, h.of_matrix_ideal_lem_3 p aux_sym_10660 ε hε aux_sym_3785 hε0 hu hu' hcard, h.of_matrix_ideal_lem_3 p aux_sym_10660 ε hε aux_sym_3785 hε0 hu hu' hcard,
    htop, hc1, aux_sym_514, inf_assoc, ← AuxStruct26.Sub.aux_eq_lem_12568]
  exact inf_eq_right.2 hpo.2.1

theorem le_of_matrix_ideal_lem_2 (ε : ℕ → 𝓞 L) (hε : idealDef_36 p.1.P ε) (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ p.1.aux_decl_50 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal (𝓞 L)), h_step_53303.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_step_53303 → h_step_53303 ≠ p.1.aux_decl_50 →
      ε N ∈ h_step_53303 ^ N)
    (hu : auxDef_8472 (h.A.pl p.1.P).T h.ω ε u) (hu' : auxDef_8472 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.aux_decl_50) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    aux_sym_10660.iso κ' (((aux_sym_10660.iso κ).symm (h.auxDef_1904 p aux_sym_10660 S)).map t) ≤ h.auxDef_1904 p aux_sym_10660 (S.map (toF t)) := by
  classical
  apply (aux_sym_10660.J κ').le_iff_le.1
  rw [aux_sym_10660.matrix_fld_10, h.aux_eq_lem_7622 p aux_sym_10660 hε hu, h.aux_eq_lem_7622 p aux_sym_10660 hε hu, h.eq_of_matrix_lem_608]
  unfold matrixDef_296
  exact le_inf ((AuxStruct26.Sub.aux_lem_91 _ inf_le_left).trans (h.A.aux_sym_6195 _ _ _))
    ((AuxStruct26.Sub.aux_lem_91 _ inf_le_right).trans (le_of_matrix_lem_93 _ _ (h.aux_lem_16573 _) hε hu t))

theorem eq_of_ideal_card_lem_2 (ε : ℕ → 𝓞 L) (hε : idealDef_36 p.1.P ε) (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ p.1.aux_decl_50 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal (𝓞 L)), h_step_53303.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_step_53303 → h_step_53303 ≠ p.1.aux_decl_50 →
      ε N ∈ h_step_53303 ^ N)
    (hu : auxDef_8472 (h.A.pl p.1.P).T h.ω ε u) (hu' : auxDef_8472 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.aux_decl_50) = (p.1.P : ℕ) ^ f) (a : aux_sym_10660.T'.AuxStruct247 (aux_sym_4202 aux_sym_247))
    (ha : ∀ (g : aux_sym_4202 aux_sym_247) {κ : Type} [Fintype κ], ∀ S ∈ aux_sym_10660.T'.C κ, aux_sym_10660.J κ (a.app g S) = (h.A.aux_sym_2198 p.1.P).app g (aux_sym_10660.J κ S))
    (g : aux_sym_4202 aux_sym_247) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    a.app g (h.auxDef_1904 p aux_sym_10660 S) = h.auxDef_1904 p aux_sym_10660 ((h.W.act.hom g).app κ S) := by
  classical
  have hm := h.aux_mem_lem_472 p aux_sym_10660 hε hu S
  apply (aux_sym_10660.J κ).injective
  rw [ha g _ hm, h.aux_eq_lem_7622 p aux_sym_10660 hε hu, h.aux_eq_lem_7622 p aux_sym_10660 hε hu,
    (h.A.aux_sym_2198 p.1.P).aux_decl_208 g (h.A.fld_288 _ _).1.1 (hu κ).1, h.A.fld_1185, ← h.aux_sym_10225,
    aux_eq_lem_6164 _ _ (h.aux_lem_16573 _) hε hu]

theorem eq_of_ideal_card_lem_4 (ε : ℕ → 𝓞 L) (hε : idealDef_36 p.1.P ε) (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ p.1.aux_decl_50 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal (𝓞 L)), h_step_53303.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_step_53303 → h_step_53303 ≠ p.1.aux_decl_50 →
      ε N ∈ h_step_53303 ^ N)
    (hu : auxDef_8472 (h.A.pl p.1.P).T h.ω ε u) (hu' : auxDef_8472 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.aux_decl_50) = (p.1.P : ℕ) ^ f) (U U' : h.W.M.Sub Unit) (hU : U ∈ h.W.aux_decl_72) (hU' : U' ∈ h.W.aux_decl_72) :
    h.auxDef_1904 p aux_sym_10660 (U ⊔ U') = h.auxDef_1904 p aux_sym_10660 U ⊔ h.auxDef_1904 p aux_sym_10660 U' := by
  classical
  apply (aux_sym_10660.J Unit).injective
  rw [aux_sym_10660.aux_eq_lem_3854, h.aux_eq_lem_7622 p aux_sym_10660 hε hu, h.aux_eq_lem_7622 p aux_sym_10660 hε hu, h.aux_eq_lem_7622 p aux_sym_10660 hε hu, map_sup,
    h.aux_eq_lem_13989 p.1.P hU hU']
  exact aux_eq_lem_13667 _ _ (h.aux_lem_16573 _) hε hu hu' _ _ (h.A.fld_288 _ _).1.1 (h.aux_lem_20121 _ _)
    (h.A.fld_288 _ _).1.2.1 (h.A.fld_288 _ _).1.1 (h.aux_lem_20121 _ _) (h.A.fld_288 _ _).1.2.1

def auxDef_5939 (ε : ℕ → 𝓞 L) (hε : idealDef_36 p.1.P ε) (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ p.1.aux_decl_50 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal (𝓞 L)), h_step_53303.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_step_53303 → h_step_53303 ≠ p.1.aux_decl_50 →
      ε N ∈ h_step_53303 ^ N)
    (hu : auxDef_8472 (h.A.pl p.1.P).T h.ω ε u) (hu' : auxDef_8472 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.aux_decl_50) = (p.1.P : ℕ) ^ f) : AuxNs281 L (𝓞 L) h.W.M p.1.P p.1.aux_decl_50 where
  inj := IsFractionRing.injective (𝓞 L) L
  aux_sym_1852 := h.W.mass
  T := aux_sym_10660.T'
  aux_sym_9743 := aux_sym_10660.aux_sym_9743
  iso := aux_sym_10660.iso
  fld_122 := aux_sym_10660.fld_122
  iso_map := aux_sym_10660.iso_map
  matrix_fld_19 := aux_sym_10660.matrix_fld_19
  fld_296 := aux_sym_10660.fld_296
  matrix_fld_21 := aux_sym_10660.matrix_fld_21
  matrix_fld_22 := aux_sym_10660.matrix_fld_22
  aux_sym_7005 := aux_sym_10660.aux_sym_7005
  matrix_fld_3 := aux_sym_10660.matrix_fld_3
  matrix_fld_23 := aux_sym_10660.matrix_fld_23
  val := aux_sym_10660.val
  aux_sym_1310 := aux_sym_10660.aux_sym_1310
  fld_2623 := aux_sym_10660.fld_2623
  scalar := aux_sym_10660.scalar
  aux_sym_2528 {κ} _ := ⟨h.auxDef_1904 p aux_sym_10660, h.mono_of_ideal_card_lem p aux_sym_10660 ε hε aux_sym_3785 hε0 hu hu' hcard⟩
  fld_288 S := h.eq_of_ideal_card_lem_5 p aux_sym_10660 ε hε aux_sym_3785 hε0 hu hu' hcard S
  fld_2377 S S' := h.eq_of_ideal_card_lem p aux_sym_10660 ε hε aux_sym_3785 hε0 hu hu' hcard S S'
  aux_sym_4424 t S S' := h.of_matrix_ideal_lem_3 p aux_sym_10660 ε hε aux_sym_3785 hε0 hu hu' hcard t S S'
  aux_sym_6195 t S := h.le_of_matrix_ideal_lem_2 p aux_sym_10660 ε hε aux_sym_3785 hε0 hu hu' hcard t S

end Ext

end aux_sym_9833.Field
