import Proofs.Derivation.DerivationMatrixDet29
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

theorem aux_lem_30307 : auxDef_9069 := by
  intro hA hB hM hP hS hc hpo aux_sym_5952 hL hK L Ω F _ _ _ _ _ _ t hb hg C h_step_34892 r d₀ d a₀ a hs
  have aux_sym_3102 := hA.mean L Ω t hb
  have aux_sym_5214 := hA.degree L Ω t hb F F F
  have hI := aux_sym_3102.fld_1035
  obtain ⟨hν, hh, -, hle, -⟩ := hB L Ω F t hb hg C 2 le_rfl
  obtain ⟨h_step_8415, -, -⟩ := hM L Ω F t hb hg C
  obtain ⟨hka, hde, -, -⟩ := hP L Ω F t hb hg C
  obtain ⟨sc, aux_sym_9701⟩ := hc L Ω t hb C.N
  obtain ⟨aux_sym_6589, -, ⟨f, hf, hft⟩, ⟨e, he⟩, hj⟩ := aux_sym_5952 L Ω F t hb hg C r d₀ d a₀ a hs
  obtain ⟨hi, hj0, -⟩ := hj e he
  have hl := hL L Ω F t hb hg C r d₀ d a₀ a hs h_step_34892 e he
  obtain ⟨aux_sym_8367, mv, -, -⟩ := aux_sym_5214.basis (C.ν 2) _ e (he ▸ hν) hi
  rw [he] at mv
  obtain ⟨sj, aux_sym_4182⟩ := aux_sym_3102.product _ hj0
  have lin : ∀ (x y : ℝ) (φ ψ : aux_sym_3292 L t → ℝ), AuxNs46 φ → AuxNs46 ψ →
      AuxNs46 (fun b => x * φ b + y * ψ b) ∧ aux_sym_181 (fun b => x * φ b + y * ψ b) = x * aux_sym_181 φ + y * aux_sym_181 ψ := by
    intro x y φ ψ h1 h2
    refine ⟨aux_sym_3102.map₂ (fun u v => x * u + y * v) φ ψ (by simp) h1 h2, ?_⟩
    rw [← hI.smul x φ h1, ← hI.smul y ψ h2]
    exact hI.add (x • φ) (y • ψ) (aux_sym_3102.map₂ (fun u _ => x * u) φ φ (by simp) h1 h1)
      (aux_sym_3102.map₂ (fun u _ => y * u) ψ ψ (by simp) h2 h2)
  obtain ⟨s1, m1⟩ := lin 1 (-1) _ _ aux_sym_8367 sj
  obtain ⟨s2, aux_sym_1112⟩ := lin 1 (-1) _ _ s1 sc
  have e2 : (fun b => 1 * (1 * aux_sym_6360 (aux_sym_10069 Ω (C.ν 2 b) e) + -1 * aux_sym_6360 (b.1 (aux_sym_211 C.X a₀ a e))) + -1 * aux_decl_273 C.N b) =
      aux_sym_3781 C a₀ a e := by
    funext b
    simp only [aux_sym_3781]
    ring
  rw [e2] at s2 aux_sym_1112
  rw [m1, ← mv, aux_sym_4182, aux_sym_9701] at aux_sym_1112
  have slope := hS L Ω F t hb hg C (le_trans (by norm_num) h_step_34892) aux_sym_6589 _ s2 fun b => (hl b).1
  have hk : C.aux_sym_5702 = 12 * ((aux_sym_2348 (C.ν 2) (C.X.R 2 0) + C.aux_decl_190) / 13) - C.aux_decl_190 := rfl
  have hd : aux_sym_181 (fun b : aux_sym_3292 L t => delta L C.X b.1) = C.aux_decl_190 := rfl
  obtain ⟨sd, aux_sym_5355⟩ := aux_sym_5214.drop_eq _ _ _ hν hh
  obtain ⟨aux_sym_7098, aux_sym_9946⟩ := lin (2000 * 10 ^ 12) (-4000) _ _ h_step_8415 s2
  have h3 := hI.mono aux_sym_3102.both sd aux_sym_7098 fun b => ((hl b).2.1).trans (le_of_eq (by ring))
  obtain ⟨aux_sym_9858, aux_sym_3185⟩ := lin (10 ^ 12) (-1) _ _ h_step_8415 s2
  obtain ⟨aux_sym_4813, aux_sym_8362⟩ := lin 1 1 _ _ sc aux_sym_9858
  have h5 := hK L Ω F t hb (C.hat 2) _ f _ hh hft aux_sym_4813 fun b v aux_sym_6589 => by
    rw [hf v aux_sym_6589]
    refine ((hl b).2.2 v aux_sym_6589).trans (mul_le_mul (le_of_eq ?_) (by exact_mod_cast (hle b v aux_sym_6589).1) (by positivity)
      (by positivity))
    congr 1
    ring
  have hW : Submodule.span Ω {q | q ∈ C.X.R 2 0 ∧ aux_sym_1211 C.X a₀ q = 0} = C.X.R 2 0 ⊓ LinearMap.ker f := by
    rw [← Submodule.span_eq (C.X.R 2 0 ⊓ LinearMap.ker f)]
    congr 1
    ext q
    exact and_congr_right fun hq => by simp [hf q hq]
  rw [aux_sym_9946, hd, ← aux_sym_5355] at h3
  rw [aux_sym_8362, aux_sym_3185, aux_sym_9701, hd] at h5
  rw [hW]
  refine ⟨by linarith, by linarith, by linarith, fun b i q hq h0 => ?_⟩
  obtain ⟨-, ⟨w, hw, hwu⟩, -⟩ := aux_sym_3102.aux_sym_4795 C.N b
  simpa [h0] using (hpo L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu q hq).2 i

end aux_sym_5167.AuxNs6291.AuxNs3879
