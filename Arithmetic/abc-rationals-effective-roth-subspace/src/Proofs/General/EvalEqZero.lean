import Proofs.Finset.NnrealFinsetCardLe12
import Proofs.Finset.FinsetListEvalLe2
import Proofs.Finset.FinsetListSum2
import Proofs.Finset.FinsetCardListIff2
import Proofs.General.OptionEval

noncomputable section

namespace aux_sym_4781.AuxNs2484
open aux_sym_4249 aux_sym_5167
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

variable {T : aux_sym_5167.AuxNs4834} {s : AuxStruct286} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem aux_eq_zero_lem_989 {𝔏 : Type} [Lattice 𝔏] [AuxStruct315 𝔏] {a b : 𝔏} (hab : a ≤ b) :
    AuxStruct315.rel a b = 0 := by
  simp [AuxStruct315.rel, inf_eq_left.mpr hab]

private theorem AuxNs1676.aux_le_lem_3266 (L : AuxNs1676 T s m dp w ε)
    {r : aux_sym_5167.AuxNs441 T.ι T.V} (hr : r ∈ T.rules) {f : aux_sym_5167.AuxNs5604 T.ι T.V} (hf : f ∈
        r.pl)
    {S S' : L.carrier} (h : S ≤ S') : L.fld_368 r f S S' ≤ 0 := by
  simpa [aux_eq_zero_lem_989 h] using L.fld_2342 r hr f hf S S'

private theorem AuxNs756.aux_sym_95 (h : AuxNs756 T s m) : 1 ≤ m := by
  refine Nat.one_le_iff_ne_zero.mpr fun h0 => ?_
  have h1 := h.fld_1245
  norm_num [h0] at h1

theorem AuxNs1676.aux_le_lem_6816 (L : AuxNs1676 T s m dp w ε) (h : AuxNs756 T s m)
    (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) (r : aux_sym_5167.AuxNs441 T.ι T.V) (hr : r ∈ T.rules)
    (f : aux_sym_5167.AuxNs5604 T.ι T.V) (hf : f ∈ r.pl) :
    L.fld_368 r f (L.evalDef_33 T true (.atom (.t r.z {f.ϖ} r.θ)))
      (L.evalDef_33 T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ 7 * w *
          ε := by
  have hm := h.aux_sym_95
  have h_step_2001 : 7 * m ^ 2 ≤ w := by nlinarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by nlinarith)
  set M : aux_sym_7815 (AuxNs1992 T) := G.AuxStruct286.M T.dep s
  set O : aux_sym_7815 (AuxNs1992 T) := G.AuxStruct286.AuxStruct4 T.dep s
  set Y : aux_sym_7815 (AuxNs1992 T) := .atom (G.AuxStruct286.aux_sym_3679 T.dep s ((r.z, true) : auxDef_2091 T) {f.ϖ}
      r.θ)
  set Y' : aux_sym_7815 (AuxNs1992 T) := .atom (G.AuxStruct286.aux_sym_3679 T.dep s (0 : auxDef_2091 T) {f.ϖ} (f.g +
      r.θ))
  have h_step_7981 : ((M ⊓ Y) ⊔ O).AuxNs366
      (fun a => AuxNs1992.AuxNs331 T m a ∧ AuxNs1992.optionDef_36 T (some r.z) a) :=
    aux_lem_7430 T s m h r.z {f.ϖ} r.θ
      ((aux_lem_10638 T h.fld_151 T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
  have h_step_16159 : ((M ⊓ Y') ⊔ O).AuxNs366
      (fun a => AuxNs1992.AuxNs331 T m a ∧ AuxNs1992.optionDef_36 T none a) :=
    aux_lem_24078 T s m h (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
      ⟨((aux_lem_15161 T h.fld_151 r hr).2 f hf).2, h.fld_151.zero⟩
  have h_step_48637 : aux_decl_877 (M ⊓ Y) + aux_decl_877 O ≤ 7 * m ^ 2 * 1 :=
    aux_lem_13064 T s m h true (.atom (.t r.z {f.ϖ} r.θ))
  have h_step_16278 : aux_decl_877 M + aux_decl_877 Y' + aux_decl_877 O ≤ 7 * m ^ 2 * 1 :=
    aux_lem_13064 T s m h false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  have aux_sym_1244 := L.eval_le_of_option_lem_2 hε (some r.z) (M ⊓ Y) O h_step_7981.1 h_step_7981.2 (by omega)
  have aux_sym_3651 := L.eval_le_of_option_lem_2 hε none M Y' h_step_16159.1.1 h_step_16159.1.2 (by omega)
  have aux_sym_3679 : L.fld_368 r f (Y.eval L.value) (Y'.eval L.value) ≤ ε :=
    L.fld_1755 r hr f hf
  have split := L.fld_2329 r hr f hf (M ⊓ Y) O
    (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value)
  have meet := L.fld_1195 r hr f hf M Y' (M.eval L.value ⊓ Y.eval L.value)
  have aux_sym_7890 := L.fld_1292 r hr f hf (M.eval L.value ⊓ Y.eval L.value)
    (M.eval L.value ⊓ Y'.eval L.value) (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value)
  have aux_sym_7706 := L.fld_1292 r hr f hf (M.eval L.value ⊓ Y.eval L.value) (Y.eval L.value)
    (Y'.eval L.value)
  have h1 := L.aux_le_lem_3266 hr hf (le_sup_right (a := M.eval L.value ⊓ Y'.eval L.value)
    (b := O.eval L.value))
  have h2 := L.aux_le_lem_3266 hr hf (le_sup_left (a := M.eval L.value ⊓ Y'.eval L.value)
    (b := O.eval L.value))
  have h3 := L.aux_le_lem_3266 hr hf
    (inf_le_left (a := M.eval L.value) (b := Y.eval L.value))
  have h4 := L.aux_le_lem_3266 hr hf
    (inf_le_right (a := M.eval L.value) (b := Y.eval L.value))
  simp only [aux_sym_7815.eval_eq_lem_21] at aux_sym_1244 split
  have h_step_44696 : ε ≤ w * ε := by nlinarith
  change L.fld_368 r f (M.eval L.value ⊓ Y.eval L.value ⊔ O.eval L.value)
    (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value) ≤ 7 * w * ε
  linarith

theorem AuxNs1676.aux_le_lem_2573 (L : AuxNs1676 T s m dp w ε) (h : AuxNs756 T s m)
    (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) (r : aux_sym_5167.AuxNs441 T.ι T.V) (hr : r ∈ T.rules)
    (f : aux_sym_5167.AuxNs5604 T.ι T.V) (hf : f ∈ r.pl) :
    L.fld_368 r f (L.evalDef_33 T true r.S) (L.evalDef_33 T false (r.K T.o)) ≤
      dp r.z f.ϖ * (f.g * s.N) * (AuxStruct315.rel (L.evalDef_33 T true r.S) (L.evalDef_33
          T false f.P) +
        AuxStruct315.rel (L.evalDef_33 T true r.S) (L.evalDef_33 T true (.atom (.t r.z
            {f.ϖ} r.θ)))) +
        10 * w * ε := by
  set S := L.evalDef_33 T true r.S
  set K := L.evalDef_33 T false (r.K T.o)
  set P := L.evalDef_33 T false f.P
  set O := L.evalDef_33 T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set t := L.evalDef_33 T true (.atom (.t r.z {f.ϖ} r.θ))
  have hm := h.aux_sym_95
  obtain ⟨h_step_19603, h_step_40027⟩ := (aux_lem_15161 T h.fld_151 r hr).2 f hf
  have h_step_33556 : aux_decl_877 f.P ≤ T.k :=
    ((aux_lem_10638 T h.fld_151 T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have hP := aux_lem_24078 T s m h f.P h_step_19603
  have hO := aux_lem_24078 T s m h (.atom (.t T.o {f.ϖ} (f.g +
      r.θ)))
    ⟨h_step_40027, h.fld_151.zero⟩
  have aux_sym_2965 : aux_decl_877 (auxDef_2052 T s false f.P) +
      aux_decl_877 (auxDef_2052 T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w :=
              by
    have h1 := aux_lem_13064 T s m h false f.P
    have h2 := aux_lem_13064 T s m h false (.atom (.t T.o {f.ϖ} (f.g +
        r.θ)))
    have h3 : 7 * m ^ 2 * aux_decl_877 f.P ≤ 7 * m ^ 2 * m :=
      Nat.mul_le_mul_left _ (h_step_33556.trans h.aux_sym_5500)
    have h4 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    simp only [aux_decl_877] at h2
    nlinarith
  have h_step_1573 : P ⊓ O ≤ K := (eval_le_lem_23 T s L.value r).2 f hf
  have e1 := L.fld_1292 r hr f hf S (P ⊓ O) K
  have e2 := L.fld_2342 r hr f hf (P ⊓ O) K
  rw [aux_eq_zero_lem_989 h_step_1573, mul_zero] at e2
  have aux_sym_7858 := L.fld_1195 r hr f hf (auxDef_2052 T s false f.P)
    (auxDef_2052 T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have aux_sym_755 := L.fld_1292 r hr f hf S t O
  have aux_sym_6595 := L.fld_2342 r hr f hf S P
  have aux_sym_8197 := L.fld_2342 r hr f hf S t
  have h_step_33036 := L.aux_le_lem_6816 h hε hw r hr f hf
  have aux_sym_8291 := L.eval_le_of_option_lem_2 hε none _ _ hP hO aux_sym_2965
  change L.fld_368 r f S (P ⊓ O) ≤ L.fld_368 r f S P + L.fld_368 r f S O +
    L.fld_1099 P O at aux_sym_7858
  change L.fld_1099 P O ≤ 3 * w * ε at aux_sym_8291
  rw [mul_add]
  linarith

end aux_sym_4781.AuxNs2484
