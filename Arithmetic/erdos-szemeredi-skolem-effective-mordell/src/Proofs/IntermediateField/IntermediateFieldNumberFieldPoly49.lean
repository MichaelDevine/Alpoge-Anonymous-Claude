module
public import Proofs.NumberField.NumberFieldPoly5
public import Proofs.Finset.FinsetCardCoeffDefs
public import Proofs.Computability.ComputableLe6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly31
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly47
public import Proofs.NumberField.NumberFieldPolySubmoduleLe2

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace AuxNs3311

variable {s : AuxNs1294} {d : ℕ} {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
  {e : Fin (aux_sym_8316 s.σ.g d) → X.K} (C : AuxNs3311 la X e) (J : ℝ)

abbrev auxDef_11353 (c : s.σ.Γ) (n : ℕ) (w : X.K) : Prop := AuxNs4991 X.F J (C.aux_sym_10431 c) (C.aux_sym_2797 c) n w

structure AuxNs193 (n : ℕ) : Prop where
  aux_sym_4716 : ∀ c, (auxDef_6454 X.F J).aux_sym_3472.size (C.G c) ≤ n
  poly : (auxDef_6454 X.F J).aux_decl_80.size C.π ≤ n
  value : ∀ a, (auxDef_6454 X.F J).size (C.a a) ≤ n
  aux_sym_10431 : ∀ c c', C.auxDef_11353 J c n (C.aux_sym_10431 c')
  aux_sym_2797 : ∀ c c', C.auxDef_11353 J c n (C.aux_sym_2797 c')
  ratio : ∀ c c' j, C.auxDef_11353 J c n (C.auxDef_13943 c c' j)

variable {C J}

theorem AuxNs193.mono {m n : ℕ} (h : C.AuxNs193 J m) (hm : m ≤ n) : C.AuxNs193 J n :=
  ⟨fun c => (h.aux_sym_4716 c).trans hm, h.poly.trans hm, fun a => (h.value a).trans hm,
    fun c c' => (h.aux_sym_10431 c c').mono hm, fun c c' => (h.aux_sym_2797 c c').mono hm, fun c c' j => (h.ratio c c' j).mono hm⟩

end AuxNs3311

theorem AuxStruct320.AuxNs5898.aux_lem_377 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {s : AuxNs1294} {d b : ℕ} {Ω : Type}
    (hs : s.AuxNs5898 b) (hd : d ≤ b) {V : AuxStruct320 s d Ω} (hV : V.AuxNs5898 b) (o : Ω) :
    (V.C o).AuxNs193 (V.J o) (aux_sym_1727^[5] G b) := by
  have hg : 2 ≤ s.σ.g := s.σ.two_le
  have hgb : s.σ.g ≤ G^[5] b := hG.aux_sym_224 5 hs.model.aux_sym_2928
  have hdb : d ≤ G^[5] b := hG.aux_sym_224 5 hd
  have hcb : auxDef_3974 s.σ.g ≤ G^[5] b := aux_le_lem_9565 hG (i := 0) (hG.aux_sym_224 0 hs.model.aux_sym_2928)
  have he := V.aux_lem_395 o
  have aux_sym_5952 : ∀ {x : ℕ} (n : ℕ), n ≤ 10 ^ 9 → x ≤ G^[n] b → x ≤ aux_sym_1727^[5] G b := fun n hn hx =>
    hG.aux_le_lem_8421 (k := 1) (hG.aux_le_lem_498 hn hx) (by norm_num)
  have hb : ∀ {x : ℕ}, x ≤ b → x ≤ aux_sym_1727^[5] G b := fun hx => hG.aux_le_lem_1728 5 hx
  have hE := fun c => (V.C o).aux_sym_4741 c
  refine ⟨fun c => aux_sym_5952 (5 + 30) (by norm_num) (aux_sym_2482.AuxNs6201.aux_le_lem_3743 hG hg hgb hdb hcb he (hE c)),
    hb (hV.poly o), fun a => hb (hV.value o a), fun c c' => ?_, fun c c' => ?_, fun c c' j => ?_⟩
  · exact (aux_sym_2482.AuxNs6201.aux_lem_25619 hG hg hgb hdb hcb he (hE c) hcb (V.aux_sym_7090 c')).mono
      (aux_sym_5952 (5 + 74) (by norm_num) le_rfl)
  · exact (aux_sym_2482.AuxNs6201.aux_lem_5648 hG hg hgb hdb hcb he (hE c) hcb (V.aux_sym_7090 c')).mono
      (aux_sym_5952 (5 + 74) (by norm_num) le_rfl)
  · exact (aux_sym_2482.AuxNs6201.aux_lem_14464 hG hg hgb hdb hcb he (hE c) hcb (V.aux_sym_7090 c' j)
      (V.aux_sym_7090 c 0)).mono (aux_sym_5952 (5 + 74) (by norm_num) le_rfl)

end aux_sym_5167.aux_sym_3096
