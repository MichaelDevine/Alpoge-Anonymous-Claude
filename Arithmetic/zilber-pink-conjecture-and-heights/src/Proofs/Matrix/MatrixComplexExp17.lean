import Proofs.Matrix.MatrixComplexDeriv25
import Proofs.Matrix.MatrixSubmoduleDeriv
import Proofs.MvPolynomial.MvpolyMatrixDet192

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs4969
open AuxNs893 AuxNs893.C aux_sym_9078 aux_sym_3620 aux_sym_3620.P aux_sym_3620.AuxNs931 Matrix Complex Finset
open AuxNs893.C.AuxNs1939 hiding aux_sym_6436 aux_sym_10951
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184)
open aux_sym_2832 (aux_sym_10858 aux_sym_358)
open AuxNs6402 (aux_sym_6047 listDef_44 pull W)
open aux_sym_4729.AuxNs475 (V)
open scoped ContDiff
variable {g r a : ℕ}

def aux_sym_10669 (u : Fin a ⊕ Fin a → ℝ) : V a := fun j => ⟨aux_decl_399 (u (.inl j)), aux_decl_131 (u (.inr j)) - 7 / 12⟩
theorem aux_mem_lem_1541 (u : Fin a ⊕ Fin a → ℝ) : aux_sym_10669 u ∈ aux_sym_4729.AuxNs475.aux_sym_8115 a := fun j => ⟨aux_lt_lem_381 _, by
  show _ < aux_decl_131 _ - 7 / 12; linarith [aux_lt_lem_113 (u (.inr j))]⟩
theorem aux_lem_2378 {w : V a} (h : w ∈ aux_sym_4729.AuxNs475.aux_sym_8115 a) : ∃ u, aux_sym_10669 u = w := by
  choose x hx using fun j => aux_eq_lem_2678 (h j).1
  refine ⟨Sum.elim x fun j => Real.sinh (Real.log ((w j).im + 1 / 4)), funext fun j => Complex.ext ((one_mul _).symm.trans (hx j)) ?_⟩
  show aux_decl_131 (Real.sinh _) - 7 / 12 = _
  rw [exp_eq_lem_11, Real.arsinh_sinh, Real.exp_log (by linarith [(h j).2])]
  ring
theorem aux_eq_lem_13382 {u v : Fin a ⊕ Fin a → ℝ} (h : aux_sym_10669 u = aux_sym_10669 v) : u = v := funext fun l => by
  rcases l with j | j
  · exact aux_eq_lem_1322 (congrArg re (congrFun h j))
  · have e : aux_decl_131 (u (.inr j)) - 7 / 12 = aux_decl_131 (v (.inr j)) - 7 / 12 := congrArg im (congrFun h j)
    rw [exp_eq_lem_11, exp_eq_lem_11] at e
    exact Real.arsinh_injective (Real.exp_injective (by linarith))

theorem aux_sym_4035 {J : Type} [Fintype J] (l : J) : (fun x : J → ℝ => (√(1 + x l * x l))⁻¹) ∈ finsetListDef J :=
  List.mem_map.2 ⟨l, mem_toList.2 (mem_univ l), rfl⟩
theorem aux_lem_15836 {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (e : I → J) {D : ℕ} {f : aux_sym_10302 I} (h : aux_sym_5576 (finsetListDef I) D f) :
    aux_sym_5576 (finsetListDef J) D fun x => f (x ∘ e) := by
  have p := (AuxNs6402.A.aux_lem_12351.1 I (finsetListDef I) 0 D).2.2.1 J e
  have s : ∀ u ∈ (finsetListDef I).map (pull e), u ∈ finsetListDef J := fun u hu => by
    obtain ⟨_, h1, rfl⟩ := List.mem_map.1 hu
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 h1
    exact aux_sym_4035 (e l)
  exact ⟨AuxNs6402.A.aux_sym_60 s (p _ h.1), AuxNs6402.A.aux_sym_60 s (p _ h.2)⟩
theorem aux_mem_lem_185 {J : Type} [Fintype J] : ∀ f ∈ finsetListDef J, ContDiff ℝ ω f := fun f hf => by
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hf
  exact (ContDiff.sqrt (by fun_prop) fun x => (aux_lt_lem_1116 _).ne').inv fun x => (Real.sqrt_pos.2 (aux_lt_lem_1116 _)).ne'

def aux_sym_4220 (o : Fin a ⊕ Fin a ⊕ Fin a) (z : V a) : ℂ := o.elim (2 * z ·) (Sum.elim (-2 * z ·) fun j => I * (z j).im)

theorem aux_lem_6673 {J : Type} [Fintype J] (e : Fin a ⊕ Fin a → J) (j : Fin a) : aux_sym_5576 (finsetListDef J) 3 fun x => aux_sym_10669 (x ∘ e) j :=
  ⟨AuxNs6402.A.up (show 2 ≤ 3 by norm_num) (Set.mem_of_eq_of_mem (funext fun _ => (one_mul _).symm) (aux_mem_lem_1511 aux_sym_4035 1 (e (.inl j)))),
    sub_mem (aux_mem_lem_1351 aux_sym_4035 (e (.inr j))) (AuxNs6402.A.aux_sym_3826 _)⟩
theorem aux_lem_25925 (τ : aux_sym_3628 g) {z : V a} (h : z ∈ aux_sym_4729.AuxNs475.aux_sym_8115 a) (o : Fin a ⊕ Fin a ⊕ Fin a) (c : Bool) : Box τ 0 (cond c 0 (aux_sym_4220 o z)) := by
  have aux_sym_6713 : (0 : ℝ) ≤ g := g.cast_nonneg
  refine ⟨0, by simp, by simp [funext_iff], fun i => by simp [sq_nonneg], le_trans (b := 2) ?_ (by nlinarith)⟩
  rcases c with _ | _
  · rcases o with j | j | j
    · simpa [aux_sym_4220, abs_mul] using (h j).1.le
    · simpa [aux_sym_4220, abs_mul] using (h j).1.le
    · simp [aux_sym_4220]
  · simp
theorem exp_eq_lem_32 (z : V a) (j : Fin a) : ex (aux_sym_4220 (.inl j) z / 2) = aux_sym_4729.AuxNs475.aux_sym_2758 z j ∧ ex (aux_sym_4220 (.inr (.inl j)) z / 2) = (aux_sym_4729.AuxNs475.aux_sym_2758 z j)⁻¹ ∧
    Real.exp (-Real.pi * (z j).im) = (ex (aux_sym_4220 (.inr (.inr j)) z / 2)).re := by
  rw [aux_sym_4729.AuxNs475.AuxNs4441.exp_eq_lem_98, ← exp_ofReal_re]
  refine ⟨congrArg exp ?_, congrArg exp ?_, congrArg (fun u => (exp u).re) ?_⟩ <;> simp only [aux_sym_4220, Sum.elim_inl, Sum.elim_inr]
  · ring
  · ring
  · push_cast
    linear_combination (-(Real.pi : ℂ) * (z j).im) * I_mul_I

theorem card_list_ne_zero_lem (aux_sym_7527 : convexComplexExpDef) (aux_sym_1193 : auxDef_3595) (aux_sym_4847 : auxDef_13114) (adj : auxDef_3765) (h_step_3116 : mvpolyComplexNormDef_13) (aux_sym_1485 : derivCardListDef) (ch : aux_sym_8136) (aux_sym_7063 : AuxNs3713) (nz : aux_sym_1148) (coe : AuxNs2224)
    (aux_sym_1215 : AuxNs6113) (aux_sym_7138 : AuxNs3054) (lim : AuxNs5132) {M b R B : ℕ} (aux_sym_1573 : aux_sym_3620.aux_sym_8606 (g + 1) M b) (hb : b ≤ R) (hr : g + r + a ≤ R) (hB : E 4 R ≤ B) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : List (aux_sym_6047 I)) (Y : (I → ℝ) → aux_sym_3628 (g + r)) (z : (I → ℝ) → V a) (s : aux_sym_10302 I),
      Fintype.card I ≤ B ∧ aux_sym_6304 L 14 B ∧ aux_sym_4729.AuxNs475.AuxNs4441.AuxStruct50 L z B ∧ (Function.Injective fun t => (Y t, z t)) ∧
      (∀ t, Y t ∈ aux_sym_10858 g r ∧ s t ≠ 0) ∧ (∀ p, aux_sym_7087 R p → ∀ w ∈ aux_sym_4729.AuxNs475.aux_sym_8115 a, ∃ t, Y t = p ∧ z t = w) ∧
      (∀ i j, aux_sym_5576 L B fun t => Y t i j) ∧ ∀ k, aux_sym_5576 L B fun t => s t * aux_sym_2832.co M (Y t) k := by
  classical
  have hM : aux_sym_5128 g M := ⟨(aux_lem_19385 3 (by omega)).trans aux_sym_1573.low, dvd_trans ⟨16, rfl⟩ aux_sym_1573.dvd⟩
  obtain ⟨I₀, _, _, Y, aux_sym_2778, -, h_step_28263, aux_sym_9215, h_step_20990, h_step_31393⟩ := ch g r
  have aux_sym_7579 : 65536 ≤ R := aux_sym_1573.aux_sym_7269.mono hb
  have aux_sym_5734 : 65536 * R ≤ R * R := Nat.mul_le_mul_right R aux_sym_7579
  have aux_sym_6544 := (aux_sym_10951 aux_sym_1573 hb (Nat.zero_le _) (Nat.zero_le _)).2.1
  have aux_sym_2016 : Fintype.card (I₀ ⊕ Fin a ⊕ Fin a) ≤ 9 * (R * R) := by
    have := aux_sym_2778.trans (Nat.mul_le_mul_left 2 (sq R ▸ Nat.pow_le_pow_left (show g + r ≤ R by omega) 2))
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have cN : Fintype.card (Option (aux_sym_6959 r) ⊕ Fin a ⊕ Fin a ⊕ Fin a) ≤ R * R + 1 := by
    have h1 : Fintype.card (aux_sym_6959 r) ≤ r * r := by simpa using Fintype.card_subtype_le fun p : Fin r × Fin r => p.1 ≤ p.2
    have h2 := Nat.mul_le_mul_left r (show r ≤ R by omega)
    have h3 := Nat.mul_le_mul_left a (show 3 ≤ R by omega)
    have h4 := Nat.mul_le_mul_right R (show r + a ≤ R by omega)
    rw [add_mul] at h4
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option]; omega
  have y2 : listDef_44 4 (finsetListDef (I₀ ⊕ Fin a ⊕ Fin a)) := aux_lem_18165 aux_sym_4035 fun f hf => let ⟨l, _, e⟩ := List.mem_map.1 hf; ⟨l, e⟩
  have aux_sym_5719 := fun i j => aux_lem_15836 (J := I₀ ⊕ Fin a ⊕ Fin a) .inl (aux_sym_9215 i j)
  have aux_sym_2275 := aux_lem_6673 (a := a) (J := I₀ ⊕ Fin a ⊕ Fin a) Sum.inr
  obtain ⟨L, l1, aux_sym_1247, aux_sym_2187, aux_sym_3555, aux_sym_10256, aux_sym_6523⟩ := gen aux_sym_7527 aux_sym_1193 aux_sym_4847 adj h_step_3116 aux_sym_1485 aux_sym_7063 nz aux_sym_1215 aux_sym_7138 lim aux_sym_1573 hb aux_sym_2016 cN y2 (τ := fun x => aux_sym_358 (Y (x ∘ Sum.inl)))
    (Z := fun k x => k.1.elim (fun o => aux_sym_10749 (o, k.2) (Y (x ∘ Sum.inl))) fun _ => 0)
    (U := fun k x => k.1.elim (fun o => aux_sym_8840 (o, k.2) (Y (x ∘ Sum.inl))) fun o => cond k.2 0 (aux_sym_4220 o (aux_sym_10669 (x ∘ Sum.inr))))
    (fun i j => aux_sym_5719 _ _) (by
      rintro ⟨o | o, _ | _⟩ i
      exacts [of_complex_lem_695 _ 0, sum_mem_of_finset_lem_13 univ fun j => aux_lem_32003 (aux_sym_5719 _ _) (of_complex_lem_695 0 (aux_sym_192 o j)), of_complex_lem_695 _ 0, of_complex_lem_695 _ 0])
    (by
      rintro ⟨o | j | j | j, _ | _⟩
      exacts [sum_mem_of_finset_lem_13 univ fun i => of_complex_lem_898 (aux_sym_192 o i) (sum_mem_of_finset_lem_13 univ fun j => aux_lem_32003 (aux_sym_5719 _ _) (of_complex_lem_695 0 (aux_sym_192 o j))), of_complex_lem_695 _ 0,
        aux_lem_31096 (of_complex_lem_898 2 (aux_sym_2275 j)) (by omega), of_complex_lem_695 _ 0, aux_lem_31096 (of_complex_lem_898 (-2) (aux_sym_2275 j)) (by omega), of_complex_lem_695 _ 0,
        aux_lem_31096 (of_complex_lem_898 I (complex_lem_112 (aux_sym_2275 j).2)) (by omega), of_complex_lem_695 _ 0])
    (fun x => (h_step_20990 _).2.1) (by
      rintro ⟨o | o, c⟩ x
      exacts [box (h_step_20990 _) (o, c), aux_lem_25925 _ (aux_mem_lem_1541 _) o c])
    (by rintro (o | o) x <;> rfl) (by rintro (o | o) x <;> rfl) (.inl none)
    fun x => by simp only [Sum.elim_inl, aux_sym_8840, cond, show aux_sym_192 (r := r) none = 0 from rfl, zero_dotProduct]
  refine ⟨_, inferInstance, inferInstance, L, fun x => Y (x ∘ Sum.inl), fun x => aux_sym_10669 (x ∘ Sum.inr),
    fun x => (P.aux_sym_8380 M (aux_sym_1184 (aux_sym_358 (Y (x ∘ Sum.inl)))))⁻¹, by omega, aux_lem_15865 aux_sym_2187 hB,
    ⟨aux_lem_3265 aux_sym_1247 hB, contDiff_pi.2 fun j => aux_lem_5529 aux_mem_lem_185 (aux_sym_2275 j), Set.ext fun w => ⟨fun ⟨x, e⟩ => e ▸ aux_mem_lem_1541 _, fun h => ?_⟩,
      fun j => ⟨aux_lem_31096 (aux_lem_26670 l1 (aux_sym_2275 j)) (by omega), ?_, ?_, ?_⟩⟩, fun x x' h => funext fun l => ?_,
    fun x => ⟨⟨(h_step_20990 _).1, show aux_sym_358 (Y _) ∈ aux_sym_5808 g from aux_eq_lem_13595 (h_step_20990 _).2.1.1 ▸ aux_mem_lem_1557 aux_sym_7527 (aux_sym_3555 x)⟩, inv_ne_zero (aux_ne_zero_lem_332 aux_sym_4847 hM (aux_sym_3555 x) 0)⟩,
    fun p hp w h => ?_, fun i j => aux_lem_31096 (aux_lem_26670 l1 (aux_sym_5719 i j)) (by omega), fun k => ?_⟩
  · obtain ⟨u, e⟩ := aux_lem_2378 h
    exact ⟨Sum.elim 0 u, e⟩
  · exact Eq.mp (congrArg _ (funext fun x => (exp_eq_lem_32 _ j).1)) (aux_lem_31096 (aux_sym_6523 (.inr (.inl j))) (show 1 ≤ B by omega))
  · exact Eq.mp (congrArg _ (funext fun x => (exp_eq_lem_32 _ j).2.1)) (aux_lem_31096 (aux_sym_6523 (.inr (.inr (.inl j)))) (show 1 ≤ B by omega))
  · exact Set.mem_of_eq_of_mem (funext fun x => (exp_eq_lem_32 _ j).2.2) (aux_lem_31096 (aux_sym_6523 (.inr (.inr (.inr j)))) (show 1 ≤ B by omega)).1
  · rcases l with l | l
    exacts [congrFun (h_step_28263 (congrArg Prod.fst h)) l, congrFun (aux_eq_lem_13382 (congrArg Prod.snd h)) l]
  · obtain ⟨x, e⟩ := h_step_31393 R (hM.1.trans (aux_sym_1573.le.1.trans hb)) p hp
    obtain ⟨u, e'⟩ := aux_lem_2378 h
    exact ⟨Sum.elim x u, e, e'⟩
  · refine Eq.mp (congrArg _ (funext fun x => ?_))
      (aux_lem_31096 (aux_lem_32003 (aux_sym_6523 (.inl k.1)) (aux_sym_10256 (.inl k.1) (k.2, none, none))) (show 1 + 1 ≤ B by omega))
    simp only [coe g r M _ k (h_step_20990 _).1, Sum.elim_inl, aux_sym_1403, aux_sym_6281, Option.elim, one_mul, aux_sym_10749, aux_sym_8840, cond]
    ring

end AuxNs5875.AuxNs4969
