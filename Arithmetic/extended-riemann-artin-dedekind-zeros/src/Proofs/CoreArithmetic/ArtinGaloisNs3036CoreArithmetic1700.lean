module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisNs692

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs3036

open AnalyticZeroFree

def coreArithmeticDef_1700 (a : ℝ) (cH : ℕ) : ℝ := (a + 12) * cH + 10 * (a + 8)

def coreArithmeticDef_2394 (d q₀ : ℕ) (x a : ℝ) : ℝ := (q₀ : ℝ) ^ (10 * d) * x ^ (4 * (a + 30))

def coreArithmeticDef_1306 (x a : ℝ) : ℕ := ⌈x ^ (2 * (a + 30))⌉₊

def logDef_10 (x a : ℝ) (P : ℕ) : ℕ := ⌈Real.log P * x ^ (a + 30)⌉₊

def logDef_32 (x a : ℝ) (q₀ P : ℕ) : ℕ := logDef_10 x a P + ⌈3 * logDef_10 x a P * Real.log q₀ / Real.log P⌉₊

def logDef_56 (x a : ℝ) (P : ℕ) : ℝ := Real.log P / (coreArithmeticDef_1306 x a * logDef_10 x a P)

def IsCoreArithmeticLePred332 (h x : ℝ) (q₀ : ℕ) : ℝ := h * x / (q₀ : ℝ) ^ 3

def coreArithmeticDef_1006 (x a h : ℝ) (q₀ P : ℕ) (hβ : 0 < IsCoreArithmeticLePred332 h x q₀) (hη : 0 < logDef_56 x a P)
    (val_fld_128 : logDef_56 x a P ≤ 1 / 50) : CoreArithmeticNs2422 :=
  ⟨IsCoreArithmeticLePred332 h x q₀, logDef_56 x a P, coreArithmeticDef_1306 x a * logDef_32 x a q₀ P, hβ, hη, val_fld_128⟩

def logDef_80 (lo : ℝ) (P : ℕ) : ℕ := ⌈Real.log (lo ^ 2) / Real.log P⌉₊

def IsLogLePred26 (x η' : ℝ) (q₀ : ℕ) : ℕ := ⌈Real.log ((q₀ : ℝ) ^ 2 / x) / η'⌉₊

def expDef_52 (x η' h : ℝ) (q₀ K₁ : ℕ) (hh : 0 < h) (hη : 0 < η') (val_fld_128 : η' ≤ 1 / 50) : CoreArithmeticNs2422 :=
  ⟨h * Real.exp (-(IsLogLePred26 x η' q₀ * η')), η', IsLogLePred26 x η' q₀ + K₁, mul_pos hh (Real.exp_pos _), hη, val_fld_128⟩

end ArtinDedekindLSeries.ArtinGaloisNs3036
