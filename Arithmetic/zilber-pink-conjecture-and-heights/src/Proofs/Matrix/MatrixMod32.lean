import Proofs.Prime.PrimeMod17
import Proofs.Matrix.MatrixFinrankComplex5
import Proofs.General.AuxLemmas1669
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe28
import Proofs.Galois.GaloisIntermediateFieldNumberFieldLe16
import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe16
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace105
import Proofs.MvPolynomial.MvpolyMatrixDet247

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs301
open aux_sym_6671 AuxNs4961 AuxNs5415 Matrix
open J (aux_le_lem_12)
section
variable (F : ℕ → ℕ) (S : aux_sym_10109)
def aux_sym_10454 := aux_sym_3388.AuxNs1431 F fun D _ b => aux_sym_1382 D b ∧ auxDef_5478 D b ∧ aux_sym_6835 b (auxDef_10054 (1 + D.n + D.n))
def auxDef_8267 : Prop := ∀ D n R, aux_sym_5021.AuxNs363 R D → n ≤ R → aux_sym_6835 (F R) (auxDef_10854 S D n) ∧ aux_sym_6835 (F R) (logDef_101 S D) ∧ aux_sym_6835 (F R) (auxDef_12875 S D)
def auxDef_13726 := X.auxDef_7314 F (auxDef_11930 S)
def auxDef_13055 := X.auxDef_7314 F (auxDef_10661 S)
def auxDef_13763 : Prop := ∀ D n R, aux_sym_5021.AuxNs363 R D → n ≤ R → aux_sym_6835 (F R) (auxDef_3047 S D n)
end
variable {F : ℕ → ℕ} {S : aux_sym_10109} {D : AuxStruct54} {R a b j n : ℕ} {P : ℕ → Prop}
theorem aux_sym_6835.up (h : aux_sym_6835 a P) (l : a ≤ b) : aux_sym_6835 b P := h.imp fun _ h => ⟨h.1.trans l, h.2⟩
theorem aux_sym_6835.aux_sym_212 (g : AuxStruct114 F) (i k : ℕ) (h : aux_sym_6835 (A j (F^[i] R)) P) (l : j + 9 * i ≤ 9 * k := by decide) : aux_sym_6835 (F^[k] R) P :=
  h.up (st' g i k le_rfl l)
theorem aux_sym_3809 (g : AuxStruct114 F) (R i k : ℕ) (l : i ≤ k := by decide) : F^[i] R ≤ F^[k] R := J.aux_lem_28344 g l R
theorem aux_sym_822 (h : aux_sym_5021.AuxNs363 R D) : aux_sym_2788 D R := let ⟨_, _, _, _, _, _, _, _, d⟩ := h; d.aux_sym_10990.2.2.1.1
theorem aux_lem_20446 (h : aux_sym_5021.AuxNs363 R D) : W.auxDef_194 D := let ⟨_, _, _, _, _, _, _, _, d⟩ := h; d.aux_sym_10990.1.cut.aux_sym_10990.1
theorem aux_sym_7331 (nm : AuxNs3439 F S) (s : aux_sym_2788 D R) (l : F R ≤ b) : aux_sym_10239 S D b := by
  obtain ⟨r, ⟨k, aux_sym_3262, -, aux_sym_5270, f, -, u⟩, -⟩ := nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  exact ⟨r.trans l, k, aux_sym_3262.trans l, aux_sym_5270, fun j h => ⟨u j h, fun ⟨P, p, e⟩ => aux_sym_7188.K.aux_lem_7548 (aux_sym_10278.J.aux_lem_1535 f p) e⟩⟩
theorem aux_sym_10315.aux_sym_5344 (h : aux_sym_10315 S D n R) : auxDef_502 S D n R := let ⟨c, l, r, z, h, _⟩ := h
  ⟨c, l, r, z, fun D ι X M a b c d e f => let ⟨⟨w, h1, h2, h3⟩, h4⟩ := h D ι X M a b c d e f
    ⟨⟨w, h1, h2⟩, fun Ξ q => let ⟨s, 𝔇, _, _, h5, _⟩ := h3 Ξ q; ⟨s, 𝔇, h5⟩, h4⟩⟩
theorem aux_lem_26380 (el : auxDef_2585) (s : aux_sym_2788 D R) : aux_sym_6835 (A 11 R) (auxDef_10054 (1 + D.n + D.n)) := by
  have aux_sym_8675 := s.1
  have := s.2.1.1
  exact aux_decl_311 (el _ (A 2 R) (aux_sym_7269 aux_sym_8675) (by repeat' first | exact aux_sym_151 ‹_› | exact up ‹_› | exact aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply AuxNs4961.ad aux_sym_8675 | apply mu aux_sym_8675 | apply aux_sym_9569 aux_sym_8675 | apply aux_sym_3081 aux_sym_8675))
theorem aux_lem_24838 (el : auxDef_2585) (eq : auxDef_3471) (s : aux_sym_2788 D R) : aux_sym_6835 (A 41 R) (auxDef_8692 D) :=
  aux_decl_311 (eq D _ (aux_sym_7269 s.1) (aux_lem_13301 (aux_lem_30134 s (aux_sym_151 le_rfl))) (aux_lem_26380 el s))

theorem aux_lem_2649 (el : auxDef_2585) (eq : auxDef_3471) (g : AuxStruct114 F) : aux_sym_3388.auxDef_3471 (aux_sym_8270 F) := fun D R b s l x m a h u => by
  obtain ⟨c, _, e⟩ := aux_lem_24838 el eq s
  obtain ⟨G, q, μ, v⟩ := (e x m a R h).1 u
  have aux_sym_8675 := s.1
  have : R ≤ R := le_rfl
  have y : (R + 2) ^ c ≤ b := (st' (j := 42) g 0 99 (show _ ≤ A 42 R from by repeat' first | exact aux_sym_151 ‹_› | exact up ‹_› | exact aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply AuxNs4961.ad aux_sym_8675 | apply aux_sym_255 aux_sym_8675 | apply aux_sym_9569 aux_sym_8675 | apply aux_sym_3081 aux_sym_8675)).trans l
  exact ⟨G, q, μ, ⟨v.sz.1, v.sz.2.1, fun p w => ⟨(v.sz.2.2 p w).1.trans y, fun i => ((v.sz.2.2 p w).2 i).trans (Int.ofNat_le.2 y)⟩⟩,
    v.aux_sym_3864, v.aut⟩
theorem aux_sym_9322 (aux_sym_10448 : AuxNs4685.auxDef_5249) (el : auxDef_2585) (ke : auxDef_3462) (pi : auxDef_1770) (eq : auxDef_3471) (g : AuxStruct114 F) (aux_sym_3555 : auxDef_4536 F) (pt : auxDef_6750 F) : aux_sym_10454 (aux_sym_8270 F) :=
  fun D R b s l => by
  have l1 := (aux_sym_3809 g R 1 99).trans l
  have s1 := aux_lem_30134 s (aux_le_lem_12 g R)
  exact ⟨⟨s1.1.trans l1, aux_lem_13301 (aux_lem_30134 s1 l1), aux_sym_3555 D R b s l1, (aux_sym_6835.aux_sym_212 g 0 99 (aux_sym_10448 D R s.1 (aux_lem_13301 s))).up l,
    (aux_sym_6835.aux_sym_212 g 1 99 (pi ke D _ s1.1 (aux_lem_13301 s1) (pt D R _ s le_rfl))).up l, (aux_sym_6835.aux_sym_212 g 0 99 (aux_lem_24838 el eq s)).up l⟩, pt D R b s l1,
    (aux_sym_6835.aux_sym_212 g 0 99 (aux_lem_26380 el s)).up l⟩
theorem aux_lem_22912 (g : AuxStruct114 F) (ws : X.aux_sym_10315 F S) (c : aux_sym_5021.AuxNs363 R D) (l : n ≤ R) : aux_sym_10315 S D (n + D.n) (F^[2] R) :=
  ws D _ _ (c.mono (aux_le_lem_12 g R)) le_add_self (st' (j := 1) g 0 1 (AuxNs4961.ad (j := 0) (aux_sym_822 c).1 l (aux_sym_822 c).2.1.1))
theorem aux_lem_25610 (aux_sym_9820 : auxDef_7219 S) (aux_sym_6602 : aux_sym_3252 S) (g : AuxStruct114 F) (nm : AuxNs3439 F S) (aux_sym_4713 : X.AuxNs3175 F) (ws : X.aux_sym_10315 F S) (sp : aux_sym_6445.AuxNs1962 F) : auxDef_8267 (aux_sym_8270 F) S :=
  fun D n R c l => by
  have s := aux_sym_822 c
  have s2 := aux_lem_30134 s (aux_sym_3809 g R 0 2)
  have aux_sym_10256 : A 20 (F^[2] R) ≤ F^[5] R := st' g 2 5 le_rfl
  have aux_sym_6329 := aux_lem_30134 s (aux_sym_151 (j := 16) (aux_sym_3809 g R 0 7))
  have z := aux_sym_9820 D _ _ (A 7 (F^[7] R)) s2.1 (aux_lem_13301 s2) (aux_sym_7331 nm s (aux_sym_3809 g R 1 2)) (aux_sym_6835.up (aux_sym_4713 _ R s.1 s.2.1.1) (aux_sym_3809 g R 1 2)) (aux_lem_22912 g ws c l)
    (aux_sym_151 (aux_sym_10256.trans (aux_sym_3809 g R 5 7))) fun y h => aux_lem_20224 g nm sp (aux_lem_30134 s (aux_sym_3809 g R 0 5)) (aux_sym_6529.aux_sym_7990.aux_lem_29261 h aux_sym_10256)
  rw [aux_eq_lem_6854] at z
  obtain ⟨a1, a2, a3⟩ := aux_sym_6602 D n _ c.aux_sym_6542 aux_sym_6329.1 (aux_lem_13301 aux_sym_6329) z
  exact ⟨aux_sym_6835.aux_sym_212 g 7 99 (aux_decl_311 (i := 46) a1), aux_sym_6835.aux_sym_212 g 7 99 (aux_decl_311 (i := 46) a2), aux_sym_6835.aux_sym_212 g 7 99 (aux_decl_311 (i := 56) a3)⟩
theorem aux_sym_7550 (aux_sym_6602 : auxDef_8267 F S) : X.auxDef_1658 F S := fun D R c => (aux_sym_6602 D 0 R c R.zero_le).2.1
theorem aux_sym_8430 (fr : auxDef_595) (h : auxDef_13383 S) (g : AuxStruct114 F) (nm : AuxNs3439 F S) (aux_sym_4826 : auxDef_6747 S F) (aux_sym_6602 : auxDef_8267 F S) : X.auxDef_13383 (aux_sym_8270 F) S := fun D R c =>
  have s := aux_lem_30134 (aux_sym_822 c) (aux_le_lem_12 g R)
  aux_sym_6835.aux_sym_212 g 1 99 (h fr D _ s.1 s.2.1.1 (aux_sym_7331 nm (aux_sym_822 c) le_rfl) (aux_sym_4826 D R _ (aux_sym_822 c) le_rfl) (aux_sym_6602 D 0 R c R.zero_le).2.2)
theorem aux_sym_7439 (aux_sym_1524 : aux_sym_9078.F.auxDef_11238) (ch : auxDef_5484) (aux_sym_8261 : auxDef_8014) (tr : auxDef_7256) (ta : auxDef_11442) (h : auxDef_3701 S) (g : AuxStruct114 F) (aux_sym_9322 : aux_sym_10454 F) (ws : X.aux_sym_10315 F S) :
    X.auxDef_3701 (aux_sym_8270 F) := fun D R c => by
  have s := aux_sym_822 c
  have aux_sym_8675 := s.1
  have := s.2.1.1
  have := det_le_lem_20 aux_sym_8675 (aux_lem_13301 s)
  obtain ⟨d1, -, d2⟩ := aux_sym_9322 D R _ s le_rfl
  obtain ⟨n, l, t⟩ := ta ch D R (F^[6] R) (aux_lem_20446 c) aux_sym_8675 ‹_› (aux_sym_3809 g R 0 6) (aux_sym_6835.aux_sym_212 g 1 6 (tr aux_sym_8261 D _ d1 d2))
    ⟨_, st' (j := 9) g 0 6 (show _ ≤ A 9 R from by repeat' first | exact aux_sym_151 ‹_› | exact up ‹_› | exact aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply AuxNs4961.ad aux_sym_8675 | apply aux_sym_255 aux_sym_8675 | apply aux_sym_9569 aux_sym_8675 | apply aux_sym_3081 aux_sym_8675), aux_sym_6929.aux_lem_31939 D (aux_lem_20446 c)⟩ fun f _ =>
      ⟨aux_sym_6835.up (aux_sym_6929.aux_sym_1633.aux_lem_29847 f) (st' (j := 13) g 0 6 (show _ ≤ A 13 R from by repeat' first | exact aux_sym_151 ‹_› | exact up ‹_› | exact aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply AuxNs4961.ad aux_sym_8675 | apply aux_sym_255 aux_sym_8675 | apply aux_sym_9569 aux_sym_8675 | apply aux_sym_3081 aux_sym_8675)),
        aux_sym_6835.up (aux_sym_6929.aux_sym_4990.det_le_lem_18 aux_sym_1524 aux_sym_6929.aux_sym_4990.aux_lem_25542 D (aux_lem_20446 c) f) (st' (j := 13) g 0 6 (show _ ≤ A 13 R from by repeat' first | exact aux_sym_151 ‹_› | exact up ‹_› | exact aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply AuxNs4961.ad aux_sym_8675 | apply aux_sym_255 aux_sym_8675 | apply aux_sym_9569 aux_sym_8675 | apply aux_sym_3081 aux_sym_8675))⟩
  have h_step_5113 := aux_lem_30134 s (aux_sym_3809 g R 0 9)
  exact aux_sym_6835.aux_sym_212 g 9 99 (h D n _ c.aux_sym_6542 h_step_5113.1 (aux_lem_13301 h_step_5113) (l.trans (aux_sym_3809 g R 6 9)) (aux_sym_6835.aux_sym_212 g 6 9 t)
    (aux_lem_22912 g ws (c.mono (aux_sym_3809 g R 0 7)) (l.trans (aux_sym_3809 g R 6 7))).aux_sym_5344)
theorem aux_sym_3243 (fr : auxDef_595) (dg : auxDef_4046 S) (aux_sym_7125 : auxDef_1313 S) (h : auxDef_3293 S) (g : AuxStruct114 F) (nm : AuxNs3439 F S) (aux_sym_9322 : aux_sym_10454 F) (ws : X.aux_sym_10315 F S)
    (aux_sym_10448 : X.auxDef_13383 F S) : auxDef_13726 (aux_sym_8270 F) S := fun D R c =>
  have s := aux_sym_822 c
  have d := (aux_sym_9322 D R _ s le_rfl).1
  aux_sym_6835.aux_sym_212 g 6 99 (h fr D _ (aux_sym_9322 D R _ s (aux_sym_3809 g R 1 6)).1 (aux_sym_7331 nm s (aux_sym_3809 g R 1 6))
    (aux_sym_6835.aux_sym_212 g 1 6 (dg fr D _ c.aux_sym_6542 d (ws D _ R c le_rfl s.2.1.1).aux_sym_5344)) (aux_sym_6835.up (aux_sym_10448 D R c) (aux_sym_3809 g R 1 6)) (aux_sym_6835.aux_sym_212 g 1 6 (aux_sym_7125 D _ d)))
theorem aux_sym_369 (ke : auxDef_3462) (h : auxDef_388 S) (g : AuxStruct114 F) (aux_sym_9322 : aux_sym_10454 F) (aux_sym_5344 : auxDef_13726 F S) (pt : finrankDef_50 S F) : auxDef_13055 (aux_sym_8270 F) S := fun D R c =>
  aux_sym_6835.aux_sym_212 g 1 99 (h ke D _ (aux_sym_9322 D R _ (aux_sym_822 c) le_rfl).1 (aux_sym_5344 D R c) (pt D R _ (aux_sym_822 c) le_rfl))
theorem aux_sym_2886 (aux_sym_3354 : auxDef_1718 S) (h : auxDef_6592 S) (g : AuxStruct114 F) (nu : X.AuxNs1720 F) (ch : X.auxDef_11313 F) (ta : X.auxDef_7120 F) (aux_sym_6602 : auxDef_8267 F S) : auxDef_13763 (aux_sym_8270 F) S :=
  fun D n R c l =>
  have b := (aux_sym_822 c).1
  have s := aux_lem_30134 (aux_sym_822 c) (aux_sym_3809 g R 0 8)
  aux_sym_6835.aux_sym_212 g 8 99 (h D n _ c.aux_sym_6542 s.1 s.2.1.1 ((aux_sym_6602 D n R c l).1.up (aux_sym_3809 g R 1 8)) (aux_sym_6835.aux_sym_212 g 1 8 (aux_sym_3354 n _ (b.trans (aux_le_lem_12 g R))
    (l.trans (aux_le_lem_12 g R)) (nu n R b l) (ch n R b l) (ta n R b l))) ((aux_sym_6602 D n R c l).2.2.up (aux_sym_3809 g R 1 8)))
end aux_sym_4729.AuxNs301
