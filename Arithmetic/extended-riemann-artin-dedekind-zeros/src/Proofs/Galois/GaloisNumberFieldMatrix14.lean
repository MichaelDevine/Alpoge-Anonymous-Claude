module

public import Proofs.Galois.GaloisNumberFieldIdealMem4
public import Proofs.Measure.MeasureIntegrableGalois
public import Proofs.Galois.GaloisNumberFieldPlace10
public import Proofs.Measure.MeasureFilterDistEqZero4

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs343

variable {h : AuxStruct6 L} {p : aux_sym_360 L} (s : AuxNs343 h p)

def aux_sym_7739 : AuxNs281 L (𝓞 L) h.W.M p.1.P p.1.aux_decl_50 :=
  ((h.aux_sym_7739 p).aux_sym_4025 s.aux_sym_283.pt.1 s.aux_lem_10371.2).comp (aux_decl_406 (aux_lem_7224 h.toExt))
    (aux_lem_32529 (aux_lem_7224 h.toExt))

def aux_sym_47 : s.aux_sym_7739.T.AuxStruct247 (aux_sym_4202 aux_sym_247) := auxDef_6618 s.aux_lem_10371.2 (h.aux_sym_2198 p) aux_sym_240 s.aux_sym_35

theorem aux_sym_8677 (g : aux_sym_4202 aux_sym_247) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    s.aux_sym_47.app g (s.aux_sym_7739.aux_sym_2528 S) = s.aux_sym_7739.aux_sym_2528 ((h.W.act.hom g).app κ S) := by
  have hΛ := s.aux_lem_10371.2
  have hcp : (aux_decl_406 (aux_lem_7224 h.toExt)).app κ ((h.W.act.hom g).app κ S) =
      (h.W.act.hom (aux_sym_240 g)).app κ ((aux_decl_406 (aux_lem_7224 h.toExt)).app κ S) :=
    (finset_eq_lem_166 h.W (aux_lem_7224 h.toExt)).choose_spec.2.2 g S
  show (h.aux_sym_2198 p).app (aux_sym_240 g) (auxDef_10758 hΛ ((h.aux_sym_7739 p).aux_sym_2528 ((aux_decl_406 (aux_lem_7224 h.toExt)).app κ S))) =
    auxDef_10758 hΛ ((h.aux_sym_7739 p).aux_sym_2528 ((aux_decl_406 (aux_lem_7224 h.toExt)).app κ ((h.W.act.hom g).app κ S)))
  rw [hcp, ← h.aux_sym_8677 p (aux_sym_240 g)]
  have hX : (h.aux_sym_7739 p).aux_sym_2528 ((aux_decl_406 (aux_lem_7224 h.toExt)).app κ S) ∈ (h.aux_sym_7739 p).T.C κ :=
    ((h.aux_sym_7739 p).fld_288 _).1.1
  unfold auxDef_10758
  rw [(h.aux_sym_2198 p).aux_decl_208 (aux_sym_240 g) ((h.aux_sym_7739 p).T.fld_1412 κ (aux_mem_lem_358 hΛ κ)) ((h.aux_sym_7739 p).T.aux_sym_7336 _ _ hX),
    (h.aux_sym_2198 p).aux_sym_9569 (aux_sym_240 g) _ _ hX, aux_eq_lem_14836 hΛ (h.aux_sym_2198 p) (s.aux_sym_35 g) κ]

theorem aux_sym_10596 (g : aux_sym_4202 aux_sym_247) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) :
    ∀ S ∈ s.aux_sym_7739.T.C κ, s.aux_sym_47.app g (s.aux_sym_7739.aux_decl_385 t S) = s.aux_sym_7739.aux_decl_385 t (s.aux_sym_47.app g S) := by
  intro S hS
  exact h.aux_sym_10596 p (aux_sym_240 g) t S hS

theorem aux_lem_8555 : ∃ (R : aux_sym_3844.{0} (aux_sym_7243 p.1.P)) (Z : aux_sym_5890 s.aux_sym_7739 p.1.ι R) (aux_sym_6895 : aux_sym_3844.AuxStruct247 (aux_sym_4202 aux_sym_247) R),
    ∀ (g : aux_sym_4202 aux_sym_247) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ),
      Z.red ((h.W.act.hom g).app κ S) = (aux_sym_6895.hom g).app κ (Z.red S) := by
  haveI : p.1.aux_decl_50.IsMaximal := (ideal_ring_hom_of_zmod_lem (p.1.P : ℕ) p.1.ι).1
  exact aux_lem_9818 s.aux_sym_7739 p.1.ι rfl s.aux_sym_47 (⟨h.W.act, h.W.fld_1840⟩ : aux_sym_3844.AuxStruct247 (aux_sym_4202 aux_sym_247) h.W.M)
    s.aux_sym_8677 s.aux_sym_10596

def aux_sym_90 (y : h.W.M.F) : ℝ := (h.aux_sym_195 p).b ((auxDef_8594 h.toExt).φ y.aux_sym_2728) s.aux_sym_283

namespace GaloisNumberFieldNs38

theorem aux_eq_lem_11688 {y : h.W.M.F} (hy : y.aux_sym_181 = 0) : y.aux_sym_2728 = y := by
  unfold aux_sym_6440.aux_sym_2728
  rw [hy, neg_zero, aux_sym_6440.aux_eq_lem_6083]

theorem aux_eq_lem_13186 (y : h.W.M.F) (c : ℝ) :
    (auxDef_8594 h.toExt).φ (y.aux_sym_366 c) = ((auxDef_8594 h.toExt).φ y).aux_sym_366 c :=
  aux_sym_6440.aux_eq_lem_550 dense_univ fun a _ => by
    simp only [auxDef_8594, auxDef_12312, aux_sym_3844.aux_eq_lem_13902, aux_sym_6440.aux_sym_3903]

theorem aux_eq_lem_13051 (y : h.W.M.F) (n : (h.aux_sym_195 p).T.toAuxStruct262.X) :
    (h.aux_sym_195 p).b ((auxDef_8594 h.toExt).φ y.aux_sym_2728) n = (h.aux_sym_195 p).b ((auxDef_8594 h.toExt).φ y) n := by
  have e : y.aux_sym_2728 = y.aux_sym_366 (-y.aux_sym_181) := rfl
  rw [e, aux_eq_lem_13186]
  have := (h.aux_sym_195 p).aux_sym_1544 1 (-y.aux_sym_181) ((auxDef_8594 h.toExt).φ y) n
  simpa using this

theorem aux_eq_zero_lem_1857 {n : s.aux_sym_7739.aux_sym_195.T.toAuxStruct262.X} (hn : s.aux_sym_7739.aux_sym_195.aux_sym_10069 n = 0) :
    (h.aux_sym_195 p).aux_sym_10069 (aux_sym_79 s.aux_lem_10371.2 n) = 0 := by
  have hΛ : (h.aux_sym_7739 p).T.toAuxStruct262.aux_sym_10069 s.aux_sym_283.pt.1 = 0 := s.aux_lem_10371.1
  have e : ((h.aux_sym_7739 p).T.aux_sym_4025 s.aux_sym_283.pt.1 s.aux_lem_10371.2).toAuxStruct262.aux_sym_10069 n.pt.1 = 0 := hn
  rw [card_eq_lem_6 s.aux_lem_10371.2 n.pt.2, hΛ] at e
  have ht : (aux_sym_79 s.aux_lem_10371.2 n).pt.1 = n.pt.1 := aux_eq_lem_5090 s.aux_lem_10371.2 n
  show (h.aux_sym_7739 p).T.toAuxStruct262.aux_sym_10069 (aux_sym_79 s.aux_lem_10371.2 n).pt.1 = 0
  calc (h.aux_sym_7739 p).T.toAuxStruct262.aux_sym_10069 (aux_sym_79 s.aux_lem_10371.2 n).pt.1 = (h.aux_sym_7739 p).T.toAuxStruct262.aux_sym_10069 n.pt.1 :=
        congrArg _ ht
    _ = 0 := by simpa using e

theorem aux_eq_lem_4917 (y : h.W.M.F) {n : s.aux_sym_7739.aux_sym_195.T.toAuxStruct262.X} (hn : s.aux_sym_7739.aux_sym_195.aux_sym_10069 n = 0) :
    s.aux_sym_7739.aux_sym_195.b y n = (h.aux_sym_195 p).b ((auxDef_8594 h.toExt).φ y) (aux_sym_79 s.aux_lem_10371.2 n) -
      (h.aux_sym_195 p).b ((auxDef_8594 h.toExt).φ y) s.aux_sym_283 := by
  have e1 := aux_eq_lem_12015 ((h.aux_sym_7739 p).aux_sym_4025 s.aux_sym_283.pt.1 s.aux_lem_10371.2) (aux_decl_406 (aux_lem_7224 h.toExt))
    (aux_lem_32529 (aux_lem_7224 h.toExt)) y n
  have e2 := aux_eq_lem_2845 s.aux_lem_10371.2 s.aux_lem_10371.1 ((auxDef_8594 h.toExt).φ y) (aux_eq_zero_lem_1857 s hn)
  have aux_sym_7858 : (aux_sym_79 s.aux_lem_10371.2).symm (aux_sym_79 s.aux_lem_10371.2 n) = n := (aux_sym_79 s.aux_lem_10371.2).symm_apply_apply n
  refine e1.trans (Eq.trans ?_ e2)
  exact congrArg (((h.aux_sym_7739 p).aux_sym_4025 s.aux_sym_283.pt.1 s.aux_lem_10371.2).aux_sym_195.b ((auxDef_8594 h.toExt).φ y)) aux_sym_7858.symm

end GaloisNumberFieldNs38

theorem aux_sym_215 : ∀ x x' : aux_sym_1917 aux_sym_247, x.AuxNs392 → x'.AuxNs392 → aux_sym_6440.aux_sym_9799 (h.W.F x) (h.W.F x') →
    ∀ n : s.aux_sym_7739.aux_sym_195.T.toAuxStruct262.X, s.aux_sym_7739.aux_sym_195.aux_sym_10069 n = 0 →
      s.aux_sym_7739.aux_sym_195.b (h.W.F x) n + s.aux_sym_7739.aux_sym_195.b (h.W.F x') n ≤ 0 := by
  intro x x' hx hx' h_step_19063 n hn
  rw [GaloisNumberFieldNs38.aux_eq_lem_4917 s _ hn, GaloisNumberFieldNs38.aux_eq_lem_4917 s _ hn]
  have h1 := aux_le_lem_6456 (h := h) (p := p) hx hx' h_step_19063 _ (GaloisNumberFieldNs38.aux_eq_zero_lem_1857 s hn)
  have h2 := s.aux_le_lem_8015 hx hx' h_step_19063
  linarith

theorem aux_sym_10282 (g : aux_sym_4202 aux_sym_247) (y : h.W.M.F) : s.aux_sym_90 (g • y) = s.aux_sym_90 y := by
  have e1 : (g • y).aux_sym_2728 = g • y.aux_sym_2728 := by
    rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_22]
    unfold aux_sym_6440.aux_sym_2728
    rw [h.W.aux_eq_lem_2644, h.W.aux_eq_lem_14757]
  have e2 : (auxDef_8594 h.toExt).φ (g • y.aux_sym_2728) = aux_sym_240 g • (auxDef_8594 h.toExt).φ y.aux_sym_2728 :=
    aux_eq_lem_10108 _ g y.aux_sym_2728
  have hfix : (h.aux_sym_2198 p).aux_decl_812 (aux_sym_240 g) s.aux_sym_283 = s.aux_sym_283 := AuxNs423.ext (Subtype.ext (s.aux_sym_35 g))
  have := AuxStruct6.aux_sym_1591 h p (aux_sym_240 g) ((auxDef_8594 h.toExt).φ y.aux_sym_2728) s.aux_sym_283
  rw [hfix] at this
  unfold aux_sym_90
  rw [e1, e2, AuxStruct53.aux_eq_lem_22]
  exact this

theorem aux_sym_7543 (y y' : h.W.M.F) (hy : y.aux_sym_181 = 0) (hy' : y'.aux_sym_181 = 0) :
    |s.aux_sym_90 y - s.aux_sym_90 y'| ≤ dist y y' * s.aux_sym_272 := by
  unfold aux_sym_90
  rw [GaloisNumberFieldNs38.aux_eq_lem_11688 hy, GaloisNumberFieldNs38.aux_eq_lem_11688 hy']
  set a := (auxDef_8594 h.toExt).φ y
  set a' := (auxDef_8594 h.toExt).φ y'
  have hl := ((h.aux_sym_195 p).dist_nnreal_eq_zero_lem a a').2.2.2.2 s.aux_sym_283 AuxNs423.o s.aux_lem_10371.1 (h.aux_sym_195 p).aux_eq_zero_lem_1065
  simp only [aux_sym_9762.aux_eq_zero_lem_492, sub_zero] at hl
  have hiso : dist a a' = dist y y' := by
    show dist (auxDef_12312 _ y) (auxDef_12312 _ y') = dist y y'
    exact (aux_sym_3844.aux_lem_16599 _ (fun A => aux_lem_32529 (aux_lem_7224 h.toExt) Unit A)).dist_eq y y'
  have hc : dist a.aux_sym_2728 a'.aux_sym_2728 ≤ dist y y' := by
    have e := aux_sym_6440.dist_eq_lem_100 (h.aux_sym_195 p).aux_sym_1852 a a'
    rw [hiso] at e
    nlinarith [dist_nonneg (x := a.aux_sym_2728) (y := a'.aux_sym_2728), dist_nonneg (x := y) (y := y'),
      sq_nonneg (a.aux_sym_181 - a'.aux_sym_181)]
  have hd : dist s.aux_sym_283 AuxNs423.o ≤ s.aux_sym_272 := s.dist_le_lem_123
  calc _ ≤ dist a.aux_sym_2728 a'.aux_sym_2728 * dist s.aux_sym_283 AuxNs423.o := hl
    _ ≤ dist y y' * s.aux_sym_272 :=
      mul_le_mul hc hd dist_nonneg dist_nonneg

theorem aux_sym_1396 : s.aux_sym_90 0 = 0 := by
  have e : (auxDef_8594 h.toExt).φ (0 : h.W.M.F) = 0 :=
    aux_sym_3844.aux_eq_zero_lem_1355 _ (fun A => aux_lem_32529 (aux_lem_7224 h.toExt) Unit A)
  have h0 : (h.aux_sym_195 p).b ((auxDef_8594 h.toExt).φ 0) s.aux_sym_283 = 0 := by
    rw [e]
    exact aux_eq_zero_lem_133 s.aux_lem_10371.1
  exact (GaloisNumberFieldNs38.aux_eq_lem_13051 (p := p) 0 s.aux_sym_283).trans h0

theorem aux_sym_9573 (y : h.W.M.F) (hy : y.aux_sym_181 = 0) : -(aux_sym_2804 (aux_sym_10645 y) * s.aux_sym_272) ≤ s.aux_sym_90 y := by
  unfold aux_sym_90
  rw [GaloisNumberFieldNs38.aux_eq_lem_11688 hy]
  exact s.aux_le_lem_10426 hy

theorem aux_sym_6076 (y : h.W.M.F) : s.aux_sym_90 y = s.aux_sym_90 y.aux_sym_2728 := by
  unfold aux_sym_90
  rw [aux_sym_6440.aux_eq_lem_9342 (h.aux_sym_195 p).aux_sym_1852]

theorem aux_sym_307 : ∀ n' : s.aux_sym_7739.aux_sym_195.T.toAuxStruct262.X, s.aux_sym_7739.aux_sym_195.aux_sym_10069 n' = 0 →
    ∃ n : (h.aux_sym_195 p).T.toAuxStruct262.X, (h.aux_sym_195 p).aux_sym_10069 n = 0 ∧
      ∀ y : h.W.M.F, (h.aux_sym_195 p).b ((auxDef_8594 h.toExt).φ y) n = s.aux_sym_90 y + s.aux_sym_7739.aux_sym_195.b y n' := by
  intro n' hn'
  refine ⟨aux_sym_79 s.aux_lem_10371.2 n', GaloisNumberFieldNs38.aux_eq_zero_lem_1857 s hn', fun y => ?_⟩
  have ho : s.aux_sym_90 y = (h.aux_sym_195 p).b ((auxDef_8594 h.toExt).φ y) s.aux_sym_283 := GaloisNumberFieldNs38.aux_eq_lem_13051 (p := p) y s.aux_sym_283
  rw [GaloisNumberFieldNs38.aux_eq_lem_4917 s y hn', ho]
  ring

def auxDef_274 : AuxNs2966 h (auxDef_8594 h.toExt) p where
  aux_sym_7739 := s.aux_sym_7739
  R := s.aux_lem_8555.choose
  res := s.aux_lem_8555.choose_spec.choose
  aux_sym_2198 := s.aux_sym_47
  aux_sym_8677 := s.aux_sym_8677
  aux_sym_10596 := s.aux_sym_10596
  aux_sym_4719 := s.aux_lem_8555.choose_spec.choose_spec.choose
  aux_sym_510 := s.aux_lem_8555.choose_spec.choose_spec.choose_spec
  line := s.aux_sym_215
  len := s.aux_sym_272
  aux_sym_596 := s.aux_sym_596
  off := s.aux_sym_90
  aux_sym_10282 := s.aux_sym_10282
  aux_sym_7543 := s.aux_sym_7543
  aux_sym_1396 := s.aux_sym_1396
  aux_sym_9573 := s.aux_sym_9573
  aux_sym_6076 := s.aux_sym_6076
  link := s.aux_sym_307

theorem aux_eq_lem_3199 : s.auxDef_274.len = s.aux_sym_272 := rfl

theorem aux_eq_lem_1368 : s.auxDef_274.aux_sym_7739 = s.aux_sym_7739 := rfl

theorem aux_eq_lem_4694 (z : h.W.M.F) :
    aux_sym_79 s.aux_lem_10371.2 (s.auxDef_274.aux_sym_344 z) = aux_sym_7026 (h.aux_sym_7739 p) s.aux_sym_283 ((auxDef_8594 h.toExt).φ z) := by
  rw [aux_eq_lem_1595 s.aux_lem_10371.2]
  exact congrArg (aux_sym_79 s.aux_lem_10371.2) (aux_eq_lem_428 ((h.aux_sym_7739 p).aux_sym_4025 s.aux_sym_283.pt.1 s.aux_lem_10371.2)
    (aux_decl_406 (aux_lem_7224 h.toExt)) (aux_lem_32529 (aux_lem_7224 h.toExt)) z)

theorem aux_eq_lem_13128 (y : h.W.M.F) {m : s.auxDef_274.X} (hm : s.auxDef_274.aux_sym_10069 m = 0) :
    s.auxDef_274.b y m = (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_5421 s.aux_sym_283 ((auxDef_8594 h.toExt).φ y) (aux_sym_79 s.aux_lem_10371.2 m) := by
  exact GaloisNumberFieldNs38.aux_eq_lem_4917 s y hm

end AuxNs343

end aux_sym_10207.AuxNs1824
