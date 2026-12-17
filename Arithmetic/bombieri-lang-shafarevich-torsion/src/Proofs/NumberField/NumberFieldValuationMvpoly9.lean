import Proofs.General.AuxLemmas639
import Proofs.NumberField.NumberFieldMvpolyRingHomLt
import Proofs.NumberField.NumberFieldPlaceFinrankLt3
import Proofs.NumberField.NumberFieldPlaceMvpolyEq15

noncomputable section

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_956 NumberField Module

namespace aux_sym_5167.AuxNs5216.AuxNs5170

inductive AuxNs306 (K L : Type) (n M c s : ℕ) where
  | unit (u : Fin n → L)
  | small (u : Fin n → L) (x : K)
  | eqn (u : Fin n → L) (x : K) (j : Fin c) (b : Fin (M + 1)) (l : Fin s)
  | integer (n : ℕ)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : AuxNs400 k K} (Δ : AuxNs4000 Y) (P : aux_sym_4157.Pair)
  (ι : P.K →+* K) (m : ℕ) {p : ℕ} (f : Fin (p + 1) → K)

abbrev AuxNs5881 : Type := AuxNs306 K P.K P.n Y.M Δ.count Δ.size

def aevalDef_34 (j : Fin Δ.count) (l : Fin Δ.size) : K := aeval Y.x (Δ.eqn j l)

def aux_decl_310 (u : Fin P.n → P.K) (y : K) (i : Fin (p + 1)) : K := (f i / ι (P.aux_sym_10671 u) ^ m) ^ Δ.level / y ^ m

def aux_sym_288 : AuxNs5881 Δ P → Option (Fin P.n → P.K)
  | .unit u => some u
  | .small u _ => some u
  | .eqn u _ _ _ _ => some u
  | .integer _ => none

def AuxNs91 : AuxNs5881 Δ P → Prop
  | .unit u => P.aux_sym_10671 u ≠ 0
  | .small u x => P.aux_sym_10671 u ≠ 0 ∧ x ≠ 0
  | .eqn u x j _ l => P.aux_sym_10671 u ≠ 0 ∧ x ≠ 0 ∧ aevalDef_34 Δ j l ≠ 0
  | .integer _ => True

open Classical in
def finsetDef_210 : AuxNs5881 Δ P → Finset K
  | .unit u => Finset.univ.image (aux_decl_310 Δ P ι m f u 1) ∪ Finset.univ.image (fun i => ι (u i)) ∪
      Finset.univ.image (fun i => (ι (u i))⁻¹)
  | .small u x => Finset.univ.image (aux_decl_310 Δ P ι m f u (x ^ Δ.level))
  | .eqn u x j b l => Finset.univ.image (aux_decl_310 Δ P ι m f u (x ^ Δ.weight j)) ∪
      Finset.univ.image (fun i => Y.x i / Y.x b) ∪
      {x * Y.x b ^ Δ.deg j / aevalDef_34 Δ j l, aevalDef_34 Δ j l / (x * Y.x b ^ Δ.deg j)} ∪
      Finset.univ.image (fun l' => aevalDef_34 Δ j l' / aevalDef_34 Δ j l)
  | .integer _ => ∅

open Classical in
def finsetDef_55 : AuxNs5881 Δ P → Finset K
  | .unit _ => ∅
  | .small _ x => {x}
  | .eqn _ x _ _ _ => {x}
  | .integer n => {((n + 2 : ℕ) : K)}

open Classical in
def finsetDef_232 (c : AuxNs5881 Δ P) : Finset K := if AuxNs91 Δ P c then finsetDef_210 Δ P ι m f c else ∅

open Classical in
def auxDef_9224 (c : AuxNs5881 Δ P) : Finset K := if AuxNs91 Δ P c then finsetDef_55 Δ P c else {1}

theorem aux_ne_zero_lem_286 {c : AuxNs5881 Δ P} {u : Fin P.n → P.K} (hc : AuxNs91 Δ P c)
    (hu : aux_sym_288 Δ P c = some u) : P.aux_sym_10671 u ≠ 0 := by
  cases c <;> simp only [aux_sym_288, Option.some.injEq, reduceCtorEq] at hu <;> subst hu <;>
    simp only [AuxNs91] at hc <;> first | exact hc | exact hc.1

theorem aux_eq_lem_12301 {c : AuxNs5881 Δ P} (hc : aux_sym_288 Δ P c = none) : ∃ n, c = .integer n := by
  cases c <;> simp only [aux_sym_288, reduceCtorEq] at hc
  exact ⟨_, rfl⟩

private theorem aux_mem_lem_22 {O : ValuationSubring K} {a : K} {e : ℕ} (he : 0 < e) (h : a ^ e ∈ O) : a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff he.ne').mp h

private theorem aux_mem_lem_798 {O : ValuationSubring K} {a y : K} {e m : ℕ} (he : 0 < e) (hy : y ∈ O)
    (hy0 : y ≠ 0) (h : a ^ e / y ^ m ∈ O) : a ∈ O := by
  refine aux_mem_lem_22 he ?_
  rw [← div_mul_cancel₀ (a ^ e) (pow_ne_zero m hy0)]
  exact mul_mem h (pow_mem hy m)

theorem aux_mem_lem_2310 {O : ValuationSubring K} {c : AuxNs5881 Δ P} {u : Fin P.n → P.K} (hc : AuxNs91 Δ P c)
    (hu : aux_sym_288 Δ P c = some u) (hA : ∀ a ∈ finsetDef_232 Δ P ι m f c, a ∈ O)
    (hB : ∀ b ∈ auxDef_9224 Δ P c, O.valuation b < 1) (i : Fin (p + 1)) : f i / ι (P.aux_sym_10671 u) ^ m ∈ O := by
  have hA' : ∀ a ∈ finsetDef_210 Δ P ι m f c, a ∈ O := by simpa only [finsetDef_232, hc, ↓reduceIte] using hA
  have hB' : ∀ b ∈ finsetDef_55 Δ P c, O.valuation b < 1 := by simpa only [auxDef_9224, hc, ↓reduceIte] using hB
  cases c with
  | unit u' =>
    simp only [aux_sym_288, Option.some.injEq] at hu
    subst hu
    have hq := hA' (aux_decl_310 Δ P ι m f u' 1 i) (by simp [finsetDef_210])
    exact aux_mem_lem_798 Δ.aux_sym_1705 (one_mem O) one_ne_zero hq
  | small u' x =>
    simp only [aux_sym_288, Option.some.injEq] at hu
    subst hu
    have hx0 : x ≠ 0 := hc.2
    have hx : x ∈ O := (O.valuation_le_one_iff x).mp (hB' x (by simp [finsetDef_55])).le
    have hq := hA' (aux_decl_310 Δ P ι m f u' (x ^ Δ.level) i) (by simp [finsetDef_210])
    exact aux_mem_lem_798 Δ.aux_sym_1705 (pow_mem hx _) (pow_ne_zero _ hx0) hq
  | eqn u' x j b l =>
    simp only [aux_sym_288, Option.some.injEq] at hu
    subst hu
    have hx0 : x ≠ 0 := hc.2.1
    have hx : x ∈ O := (O.valuation_le_one_iff x).mp (hB' x (by simp [finsetDef_55])).le
    have hq := hA' (aux_decl_310 Δ P ι m f u' (x ^ Δ.weight j) i) (by simp [finsetDef_210])
    exact aux_mem_lem_798 Δ.aux_sym_1705 (pow_mem hx _) (pow_ne_zero _ hx0) hq
  | integer n => simp [aux_sym_288] at hu

theorem aux_lem_21353 [NumberField k] (h_step_49886 : numberFieldAlgHomDef_23) {τ : Fin p → K} (h_step_23817 : Δ.algHomDef_213 m τ f)
    {h : P.n = p} {τ₀ : Fin P.n → P.K} {f₀ : Fin (p + 1) → P.K} (hbase : AuxNs311 (k := k) τ f P ι h τ₀ f₀)
    (O : ValuationSubring K) : ∃ c : AuxNs5881 Δ P, AuxNs91 Δ P c ∧ (∀ a ∈ finsetDef_232 Δ P ι m f c, a ∈ O) ∧
      ∀ b ∈ auxDef_9224 Δ P c, O.valuation b < 1 := by
  classical
  rcases aux_sym_3400 (k := k) O with ⟨n, hn⟩ | hk
  · refine ⟨.integer n, trivial, ?_, ?_⟩
    · simp [finsetDef_232, AuxNs91, finsetDef_210]
    · simpa [auxDef_9224, AuxNs91, finsetDef_55] using hn
  obtain ⟨u, y, aux_sym_5952, hy0, hq, h_step_49023⟩ := h_step_49886 k K Y Δ p m τ f P ι h τ₀ f₀ h_step_23817 hbase O hk
  rcases h_step_49023 with ⟨hu, rfl⟩ | ⟨x, hx, rfl | ⟨j, ⟨b, l, hb, aux_sym_6589, hmax⟩, rfl⟩⟩
  · have hV : AuxNs91 Δ P (.unit u) := aux_sym_5952
    refine ⟨.unit u, hV, ?_, ?_⟩
    · simp only [finsetDef_232, hV, ↓reduceIte, finsetDef_210, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact hq i
      · exact (O.valuation_le_one_iff _).mp (hu i).le
      · exact (O.valuation_le_one_iff _).mp (by rw [map_inv₀, hu i, inv_one])
    · simp [auxDef_9224, hV, finsetDef_55]
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow Δ.aux_sym_1705.ne')
    have hV : AuxNs91 Δ P (.small u x) := ⟨aux_sym_5952, hx0⟩
    refine ⟨.small u x, hV, ?_, ?_⟩
    · simp only [finsetDef_232, hV, ↓reduceIte, finsetDef_210, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ⟨i, rfl⟩
      exact hq i
    · simpa [auxDef_9224, hV, finsetDef_55] using hx
  · have hxb : Y.x b ^ Δ.deg j ≠ 0 := pow_ne_zero _ (Y.x_ne b)
    have hv' : O.valuation x = O.valuation (aevalDef_34 Δ j l / Y.x b ^ Δ.deg j) := aux_sym_6589
    have hE : aevalDef_34 Δ j l ≠ 0 := by
      intro hE
      obtain ⟨l', hl'⟩ := Δ.proper j
      have h0 := hmax l'
      rw [show aeval Y.x (Δ.eqn j l) = 0 from hE, map_zero, le_zero_iff, Valuation.zero_iff] at h0
      exact hl' h0
    have h_step_20144 : O.valuation (aevalDef_34 Δ j l / Y.x b ^ Δ.deg j) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (div_ne_zero hE hxb)
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hv'
      exact h_step_20144 hv'.symm
    have hV : AuxNs91 Δ P (.eqn u x j b l) := ⟨aux_sym_5952, hx0, hE⟩
    have hunit : O.valuation (x * Y.x b ^ Δ.deg j / aevalDef_34 Δ j l) = 1 := by
      rw [show x * Y.x b ^ Δ.deg j / aevalDef_34 Δ j l = x / (aevalDef_34 Δ j l / Y.x b ^ Δ.deg j) by
        field_simp, map_div₀, hv', div_self h_step_20144]
    refine ⟨.eqn u x j b l, hV, ?_, ?_⟩
    · simp only [finsetDef_232, hV, ↓reduceIte, finsetDef_210, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      rintro a (((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl | rfl) | ⟨l', rfl⟩)
      · exact hq i
      · exact hb i
      · exact (O.valuation_le_one_iff _).mp hunit.le
      · refine (O.valuation_le_one_iff _).mp ?_
        rw [← inv_div, map_inv₀, hunit, inv_one]
      · refine (O.valuation_le_one_iff _).mp ?_
        rw [map_div₀]
        exact div_le_one_of_le₀ (hmax l') zero_le
    · simpa [auxDef_9224, hV, finsetDef_55] using hx

end aux_sym_5167.AuxNs5216.AuxNs5170
