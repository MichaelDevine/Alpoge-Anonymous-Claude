module

public import Proofs.Galois.GaloisNumberFieldDistLe3
public import Proofs.Metric.DistNnreal4
public import Proofs.Measure.MeasureFilterDistEqZero4

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisNumberFieldNs115

variable {h : AuxStruct6 L} {c : FinsetStruct h.toExt} {p : aux_sym_360 L}

theorem aux_sym_2541 (S : AuxNs2966 h c p) (y y' : h.W.M.F) {n : S.X} (hn : S.aux_sym_10069 n = 0) :
    |S.b y n - S.b y' n| ≤ dist y y' * dist n AuxNs423.o := by
  have h_step_42243 : aux_sym_4249.aux_sym_127 (h.W.M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact h.W.mass
  have key := (S.aux_sym_195.dist_nnreal_eq_zero_lem y y').2.2.2.2 n AuxNs423.o hn S.aux_sym_195.aux_eq_zero_lem_1065
  rw [S.aux_sym_195.aux_eq_zero_lem_492, S.aux_sym_195.aux_eq_zero_lem_492, sub_zero, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (aux_sym_4249.aux_sym_6440.dist_le_lem_184 h_step_42243 y y') dist_nonneg)

theorem aux_eq_lem_3435 (S : AuxNs2966 h c p) (y : h.W.M.F) {n : S.X} (hn : S.aux_sym_10069 n = 0) : S.b y.aux_sym_2728 n = S.b y n := by
  have h_step_42243 : aux_sym_4249.aux_sym_127 (h.W.M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact h.W.mass
  have key := (S.aux_sym_195.dist_nnreal_eq_zero_lem y.aux_sym_2728 y).2.2.2.2 n AuxNs423.o hn S.aux_sym_195.aux_eq_zero_lem_1065
  rw [S.aux_sym_195.aux_eq_zero_lem_492, S.aux_sym_195.aux_eq_zero_lem_492, sub_zero, sub_zero, aux_sym_4249.aux_sym_6440.aux_eq_lem_9342 h_step_42243, dist_self, zero_mul] at key
  have := abs_nonpos_iff.mp key
  change S.aux_sym_195.b y.aux_sym_2728 n = S.aux_sym_195.b y n
  linarith

theorem dist_le_lem_93 (S : AuxNs2966 h c p) {yp yh aux_sym_10926 fa p₁ : h.W.M.F} {n : S.X} (hn : S.aux_sym_10069 n = 0) :
    S.b yh n + S.b fa n - S.b (yh ⊞₂ fa) n -
        (2 * dist yp yh + 2 * dist aux_sym_10926 fa + dist p₁ (yp ⊞₂ aux_sym_10926)) * dist n AuxNs423.o ≤
      S.b yp n + S.b aux_sym_10926 n - S.b p₁ n := by
  have e1 := aux_sym_2541 S yp yh hn
  have e2 := aux_sym_2541 S aux_sym_10926 fa hn
  have aux_sym_7858 := aux_sym_2541 S p₁ (yh ⊞₂ fa) hn
  have hd : dist p₁ (yh ⊞₂ fa) ≤ dist p₁ (yp ⊞₂ aux_sym_10926) + (dist yp yh + dist aux_sym_10926 fa) := by
    have := dist_triangle p₁ (yp ⊞₂ aux_sym_10926) (yh ⊞₂ fa)
    have := dist_lem_19 yp aux_sym_10926 yh fa
    linarith
  have aux_sym_1930 : 0 ≤ dist n AuxNs423.o := dist_nonneg
  have hm := mul_le_mul_of_nonneg_right hd aux_sym_1930
  rw [abs_le] at e1 e2 aux_sym_7858
  nlinarith [e1.1, e1.2, e2.1, e2.2, aux_sym_7858.1, aux_sym_7858.2, hm]

theorem dist_le_of_nnreal_lem (S : AuxNs2966 h c p) {yp yh aux_sym_10926 fa F p₁ p₂ y₂ : h.W.M.F} (t ρ : ℝ≥0) (hρ : 0 < ρ)
    (h2 : yh.aux_sym_181 = 0) (h4 : fa.aux_sym_181 = 0) (hF : F.aux_sym_181 = 0) (aux_sym_10106 : p₂.aux_sym_181 = 0) :
    S.b yh (S.aux_sym_344 (t • F)) + S.b fa (S.aux_sym_344 (t • F)) -
        t * (aux_sym_6129 (yh ⊞₂ fa) F + aux_sym_2804 (yh ⊞₂ fa) ^ 2 / (2 * ρ)) -
        (2 * dist yp yh + 2 * dist aux_sym_10926 fa + dist p₁ (yp ⊞₂ aux_sym_10926) + dist p₂ (p₁ ⊞₂ y₂) + 2 * dist y₂ (ρ • F)) *
          (t * aux_sym_2804 F) ≤
      S.b yp (S.aux_sym_344 (t • F)) + S.b aux_sym_10926 (S.aux_sym_344 (t • F)) - (S.b p₂ (S.aux_sym_344 (t • F)) - S.b y₂ (S.aux_sym_344 (t • F))) := by
  have h_step_42243 : aux_sym_4249.aux_sym_127 (h.W.M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact h.W.mass
  have hz : (yh ⊞₂ fa).aux_sym_181 = 0 := by rw [aux_sym_4249.aux_sym_6440.aux_eq_lem_2289, h2, h4, add_zero]
  have hn : S.aux_sym_10069 (S.aux_sym_344 (t • F)) = 0 := (S.aux_sym_195.dist_nnreal_eq_zero_lem (t • F) (t • F)).2.1
  have htF : (t • F).aux_sym_181 = 0 := by rw [aux_sym_4249.aux_sym_6440.aux_sym_1080, hF, mul_zero]
  have h_step_26213 : (ρ • F).aux_sym_181 = 0 := by rw [aux_sym_4249.aux_sym_6440.aux_sym_1080, hF, mul_zero]
  have hdn : dist (S.aux_sym_344 (t • F)) AuxNs423.o = t * aux_sym_2804 F := by
    have h0 := S.aux_sym_195.dist_eq_lem_21 (t • F)
    rw [aux_sym_9833.aux_eq_lem_12444 htF, aux_eq_lem_14871] at h0
    exact h0
  have e1 : |S.b yp (S.aux_sym_344 (t • F)) - S.b yh (S.aux_sym_344 (t • F))| ≤ dist yp yh * (t * aux_sym_2804 F) := by
    rw [← hdn]; exact aux_sym_2541 S yp yh hn
  have e2 : |S.b aux_sym_10926 (S.aux_sym_344 (t • F)) - S.b fa (S.aux_sym_344 (t • F))| ≤ dist aux_sym_10926 fa * (t * aux_sym_2804 F) := by
    rw [← hdn]; exact aux_sym_2541 S aux_sym_10926 fa hn
  have aux_sym_8801 := AuxNs2966.dist_le_of_nnreal_lem_38 S t ρ hρ hF hz aux_sym_10106 (aux_sym_4249.aux_sym_6440.aux_eq_zero_lem_991 h_step_42243 y₂)
  rw [aux_eq_lem_3435 S y₂ hn] at aux_sym_8801
  have hy₂ : dist y₂.aux_sym_2728 (ρ • F) ≤ dist y₂ (ρ • F) := by
    have := aux_sym_4249.aux_sym_6440.dist_le_lem_184 h_step_42243 y₂ (ρ • F)
    rwa [aux_sym_9833.aux_eq_lem_12444 h_step_26213] at this
  have hd : dist p₂ ((yh ⊞₂ fa) ⊞₂ ρ • F) ≤
      dist p₂ (p₁ ⊞₂ y₂) + (dist p₁ (yp ⊞₂ aux_sym_10926) + (dist yp yh + dist aux_sym_10926 fa) + dist y₂ (ρ • F)) := by
    have := dist_triangle p₂ (p₁ ⊞₂ y₂) ((yh ⊞₂ fa) ⊞₂ ρ • F)
    have := dist_lem_19 p₁ y₂ (yh ⊞₂ fa) (ρ • F)
    have := dist_triangle p₁ (yp ⊞₂ aux_sym_10926) (yh ⊞₂ fa)
    have := dist_lem_19 yp aux_sym_10926 yh fa
    linarith
  have aux_sym_1930 : 0 ≤ (t : ℝ) * aux_sym_2804 F := mul_nonneg t.2 (aux_sym_6881 _)
  have hm := mul_le_mul_of_nonneg_left hd aux_sym_1930
  have aux_sym_3668 := mul_le_mul_of_nonneg_left hy₂ aux_sym_1930
  rw [abs_le] at e1 e2
  nlinarith [e1.1, e1.2, e2.1, e2.2, aux_sym_8801, hm, aux_sym_3668]

end GaloisNumberFieldNs115

end aux_sym_10207
