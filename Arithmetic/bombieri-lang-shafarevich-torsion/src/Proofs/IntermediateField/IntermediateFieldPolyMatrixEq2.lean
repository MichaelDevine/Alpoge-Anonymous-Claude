import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.NumberField.NumberFieldPolyMatrixNeZero2
import Proofs.MvPolynomial.MvpolyMatrixSubmodule32
import Proofs.Matrix.MatrixComplexNorm5

namespace AuxNs4304.AuxNs98

namespace AuxNs1426

open AuxNs2092.K aux_sym_1701 aux_sym_9917 AuxNs1944 aux_sym_4240 aux_sym_4240.K aux_sym_4240.K.aux_sym_11009 Matrix Polynomial

theorem aux_eq_lem_9172 (e : aux_sym_4014 →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) : ∃ z, e z = x := by
  have q₀ : minpoly ℚ x ≠ 0 := minpoly.ne_zero h.isIntegral
  set P := (minpoly ℚ x).map (algebraMap ℚ aux_sym_4014)
  have sp : P.Splits := IsAlgClosed.splits P
  have he : e.comp (algebraMap ℚ aux_sym_4014) = algebraMap ℚ ℂ := RingHom.ext_rat _ _
  have ne : P.map e ≠ 0 := by
    rw [Polynomial.map_map, he]
    exact Polynomial.map_ne_zero q₀
  have hx : x ∈ (P.map e).roots := by
    rw [mem_roots ne, Polynomial.map_map, he, IsRoot, eval_map, ← aeval_def, minpoly.aeval]
  rw [sp.roots_map_of_ne_zero ne, Multiset.mem_map] at hx
  obtain ⟨z, -, hz⟩ := hx
  exact ⟨z, hz⟩

theorem aux_ne_zero_lem_225 {g : ℕ} (a : aux_sym_9092 (Fin g)) : ∃ (M : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)), M ≠ 0 ∧ 2 ∣ M ∧
    aux_sym_152 a = AuxNs4304.aux_decl_185 M l := by
  obtain ⟨m, m₀, hm⟩ := AuxNs4764.aux_lem_29426 a
  obtain ⟨z, hz⟩ := MvpolyMatrixNs4.aux_iff_lem_550.1 hm
  refine ⟨2 * m, 2 • z, by positivity, dvd_mul_right 2 m, ?_⟩
  have m₁ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀
  have h1 (i) : (m : ℚ) * a.1 i = z.1 i := by simpa [MvpolyMatrixNs4.aux_sym_7502] using congrFun (congrArg Prod.fst hz) i
  have h2 (i) : (m : ℚ) * a.2 i = z.2 i := by simpa [MvpolyMatrixNs4.aux_sym_7502] using congrFun (congrArg Prod.snd hz) i
  ext i
  · have := congrArg (fun q : ℚ => (q : ℝ)) (h1 i)
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    simp only [aux_sym_152, AuxNs4304.aux_decl_185, aux_sym_5846, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    push_cast [nsmul_eq_mul]
    rw [← this]
    field_simp
  · have := congrArg (fun q : ℚ => (q : ℝ)) (h2 i)
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    simp only [aux_sym_152, AuxNs4304.aux_decl_185, aux_sym_5846, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    push_cast [nsmul_eq_mul]
    rw [← this]
    field_simp

theorem exists_of_matrix_ring_hom_lem {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) (e : aux_sym_4014 →+* ℂ) {κ : ℂ} (aux_sym_6518 : κ ≠ 0)
    (alg : ∀ b, IsAlgebraic ℚ (aux_sym_1156 8 Ω b / κ)) : ∃ (E : ℚ → aux_sym_4014) (θ : aux_sym_9092 (Fin g) → aux_sym_4014), aux_sym_6412 e Ω κ E θ := by
  choose E hE using fun t : ℚ => aux_eq_lem_9172 e (aux_sym_6445.aux_lem_23223 t)
  have (a : aux_sym_9092 (Fin g)) : ∃ z, e z = aux_sym_4578 Ω (aux_sym_152 a) / κ := by
    refine aux_eq_lem_9172 e ?_
    obtain ⟨M, l, M₀, two, hl⟩ := aux_ne_zero_lem_225 a
    have := aux_lem_19532 (N := 1) h aux_sym_6518 alg M₀ two (one_dvd M) l 0
    have e0 : aux_sym_283 (0 : aux_sym_6119 (Fin g) 1) = 0 := by ext <;> simp [aux_sym_283]
    rw [aux_lem_22775 h.1, aux_sym_79, e0, add_zero, ← hl] at this
    simpa [sym, AuxNs2092.K.ex] using this
  choose θ hθ using this
  exact ⟨E, θ, ⟨h, hE, fun a => by rw [hθ, mul_div_cancel₀ _ aux_sym_6518]⟩⟩

section Reduction

variable {g : ℕ} {e : aux_sym_4014 →+* ℂ} {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ} {E : ℚ → aux_sym_4014} {θ : aux_sym_9092 (Fin g) → aux_sym_4014}
  {p : ℕ} [Fact p.Prime] {ε : aux_sym_4014 →+* PadicAlgCl p}

theorem aux_eq_lem_8149 (aux_sym_5355 : aux_sym_6412 e Ω c E θ) (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (h_step_43086 : 8 ∣ r)
    (u : AuxStruct77 ε fun b : aux_sym_6119 (Fin g) r => θ (aux_sym_9366 b)) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (E' : ℚ → F) (θ' : aux_sym_9092 (Fin g) → F), aux_sym_4644 E' θ' ∧ AuxNs2836 2 θ' ∧
      AuxNs5902 E' ∧ ∀ (γ : RingAut aux_sym_4014) (w : aux_sym_4014) (a a' : aux_sym_9092 (Fin g)), ringHomPrimeNormDef_7 ε 1 γ →
        (∀ b, γ (aux_sym_10744 4 E θ a b) = w * aux_sym_10744 4 E θ a' b) → ∃ c, ∀ b, aux_sym_10744 4 E' θ' a b = c * aux_sym_10744 4 E' θ' a' b := by
  have h := aux_lem_29175 aux_sym_5355
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := AuxNs4764.aux_sym_195 ε
  obtain ⟨m, ϑ, m0, hθ, aux_sym_8905⟩ := aux_ne_zero_lem_65 hR hρ t h h_step_43086 r₀ u
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (norm_eq_lem_57 h s).le⟩
  have k := of_ring_hom_subring_lem_2 ρ h (e := w) m0 (fun _ => rfl) hθ
  have t' := aux_ne_zero_lem_249 (F := F) t
  have s := k.aux_sym_251 t' h_step_43086 r₀ aux_sym_8905
  have un {x : R} : ρ x ≠ 0 ↔ ‖ε x‖ = 1 := by
    rw [Ne, hρ, not_lt, ((hR _).1 x.2).ge_iff_eq]
  have k' : aux_sym_4644 (fun s => ε (E s)) fun a => ε (ϑ a) := of_ring_hom_subring_lem_2 (ε.comp R.subtype) h (e := w) m0 (fun _ => rfl) hθ
  have two : ‖(2 : PadicAlgCl p)‖ = 1 := by
    rw [← map_ofNat (ε.comp R.subtype) 2]
    exact (un (x := 2)).1 ((map_ofNat ρ 2).trans_ne t')
  have ne (a) : ∃ b : aux_sym_6119 (Fin g) 4, ε (ϑ (a + aux_sym_9366 b)) ≠ 0 := by
    obtain ⟨b, o⟩ := Function.ne_iff.1 (aux_sym_5355.sg.aux_ne_zero_lem_1108 (m := 4) (by decide) four_ne_zero (aux_sym_152 ((4 : ℚ)⁻¹ • a)))
    rw [aux_sym_2264.aux_eq_lem_931 aux_sym_5355, aux_sym_10744, show 4 • (4 : ℚ)⁻¹ • a = a by module, hθ] at o
    exact ⟨b, fun z => o (by simp [(map_eq_zero ε).1 z])⟩
  have s' := aux_lem_10829 k t' s fun a => by
    obtain ⟨b, o⟩ := norm_eq_lem_109 k' two (norm_eq_lem_57 h) (fun a => (hR _).1 (ϑ a).2)
      (fun a d => (s a d).imp fun b o => ⟨o.1, un.1 o.2⟩) ne a
    exact ⟨b, un.2 o⟩
  refine ⟨F, _, inferInstance, _, _, k, s', fun n hn => ?_, fun γ y a a' f hy => ?_⟩
  · have n0 : n ≠ 0 := by
      rintro rfl
      simp at hn
    have : NeZero (n : F) := ⟨hn⟩
    have p1 : IsPrimitiveRoot (w (2 / n)) n := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_ (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp n n0 using 1
      change e (E _) = _
      rw [aux_sym_5355.ex, AuxNs2092.K.ex]
      congr 1
      push_cast
      ring
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic n ρ]
    exact (p1.isRoot_cyclotomic (Nat.pos_of_ne_zero n0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : aux_sym_9092 (Fin g) → aux_sym_6119 (Fin g) 4 → R,
      (∀ a b, aux_sym_10744 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧ ∀ a b, aux_sym_10744 4 E θ a b = m * x a b :=
    ⟨fun a b => w (aux_sym_4960 (aux_sym_9366 b) (4 • a)) * ϑ (4 • a + aux_sym_9366 b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [aux_sym_10744, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  let τ : AuxNs181 (⊥ : AuxStruct297) := ⟨γ, fun z hz => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hz
    exact RingHom.congr_fun (RingHom.ext_rat ((γ : aux_sym_4014 →+* aux_sym_4014).comp (algebraMap ℚ aux_sym_4014)) (algebraMap ℚ aux_sym_4014)) q⟩
  simp only [v]
  refine (aux_ne_zero_lem_474 hR hρ one_ne_zero (τ := τ) f (κ := y * m / γ m) (fun b => ?_)
    (by simpa only [v] using aux_ne_zero_lem_51 k s' a) (by simpa only [v] using aux_ne_zero_lem_51 k s' a')).imp
    fun _ o b => (pow_one _).symm.trans (o.2 b)
  have := hy b
  rw [v', v', map_mul] at this
  change γ _ = _
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero γ).2 m0), mul_comm, this, mul_assoc]

end Reduction

end AuxNs1426

open AuxNs2092.K aux_sym_1701 aux_sym_9917 AuxNs1944 aux_sym_4240 aux_sym_4240.K AuxNs1426 in
theorem aux_sym_1676 : AuxNs1426 := by
  intro g p _ Ω e ι y σ γ a a' n κ h t hy hl hσ f hn hna hκ
  obtain ⟨c, c₀, hc⟩ := hy
  have hcb (b : aux_sym_6119 (Fin g) 8) : aux_sym_1156 8 Ω b = c * e (y b) := congrFun hc b
  have alg (b) : IsAlgebraic ℚ (aux_sym_1156 8 Ω b / c) := by
    rw [hcb, mul_div_cancel_left₀ _ c₀]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y b)).algHom e.toRatAlgHom
  obtain ⟨E, θ, aux_sym_5355⟩ := AuxNs1426.exists_of_matrix_ring_hom_lem h e c₀ alg
  have aux_sym_5985 := aux_lem_29175 aux_sym_5355
  have aux_sym_5661 (b : aux_sym_6119 (Fin g) 8) : aux_sym_152 (aux_sym_9366 b) = aux_sym_283 b := by
    ext i <;> simp [aux_sym_152, aux_sym_9366, aux_sym_283]
  have h_step_17857 (b : aux_sym_6119 (Fin g) 8) : θ (aux_sym_9366 b) = y b := by
    refine e.injective (mul_left_cancel₀ c₀ ?_)
    rw [← aux_sym_5355.aux_sym_5344, aux_sym_5661, ← hcb, aux_sym_1156]
  have aux_sym_1573 : AuxStruct77 ι fun b : aux_sym_6119 (Fin g) 8 => θ (aux_sym_9366 b) := fun b => by
    obtain ⟨b₄, o⟩ := Function.ne_iff.1
      (aux_sym_5355.sg.aux_ne_zero_lem_1108 (m := 4) (by decide) four_ne_zero (aux_sym_152 ((4 : ℚ)⁻¹ • aux_sym_9366 b)))
    rw [aux_sym_2264.aux_eq_lem_931 aux_sym_5355, aux_sym_10744, show 4 • (4 : ℚ)⁻¹ • aux_sym_9366 b = aux_sym_9366 b by module] at o
    have o' : θ (aux_sym_9366 b + aux_sym_9366 b₄) ≠ 0 := fun z => o (by rw [z, mul_zero, map_zero, mul_zero]; rfl)
    obtain ⟨d, hd⟩ := MvpolyMatrixNs52.aux_mem_lem_2344 (by norm_num : (8 : ℕ) ≠ 0) (c := aux_sym_9366 b + aux_sym_9366 b₄) (by
      rw [smul_add]
      refine add_mem (MvpolyMatrixNs4.aux_mem_lem_1292 (by norm_num) b) ?_
      rw [show (8 : ℕ) = 2 * 4 from rfl, mul_smul]
      exact nsmul_mem (MvpolyMatrixNs4.aux_mem_lem_1292 four_ne_zero b₄) 2)
    have hper := aux_sym_5985.aux_sym_2332.aux_sym_5201 (aux_sym_9366 d) _ hd
    rw [add_sub_cancel] at hper
    have d₀ : θ (aux_sym_9366 d) ≠ 0 := fun z => o' (by rw [hper, z, mul_zero])
    refine ⟨d, ?_, d₀, fun b' => ?_⟩
    · have : 4 • (aux_sym_9366 d - aux_sym_9366 b) = 4 • aux_sym_9366 b₄ - 4 • (aux_sym_9366 b + aux_sym_9366 b₄ - aux_sym_9366 d) := by module
      rw [this]
      exact sub_mem (MvpolyMatrixNs4.aux_mem_lem_1292 four_ne_zero b₄) (nsmul_mem hd 4)
    · show ‖ι (θ (aux_sym_9366 b'))‖ ≤ ‖ι (θ (aux_sym_9366 d))‖
      rw [h_step_17857, h_step_17857]
      by_cases z : y b' = 0
      · simp [z]
      · exact (hl b' d z (h_step_17857 d ▸ d₀)).le
  obtain ⟨F, _, _, E', θ', h_step_15555, h_step_34343, prim', red⟩ := AuxNs1426.aux_eq_lem_8149 aux_sym_5355 t (r := 8) (by norm_num) dvd_rfl aux_sym_1573
  have aux_sym_4565 (x : aux_sym_9092 (Fin g)) (b : aux_sym_6119 (Fin g) 4) : matrixComplexDef_182 4 Ω b (aux_sym_152 x) = c * e (aux_sym_10744 4 E θ x b) := by
    rw [← aux_sym_2264.aux_eq_lem_931 aux_sym_5355]
    rw [matrixComplexDef_182, aux_lem_22775 h.1]
    rfl
  have key (b) : σ c * e (γ (aux_sym_10744 4 E θ a b)) = κ * c * e (aux_sym_10744 4 E θ a' b) := by
    have := congrFun hκ b
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, aux_sym_4565] at this
    rw [map_mul, hσ] at this
    rw [this, mul_assoc]
  have h_step_21984 : σ c ≠ 0 := (map_ne_zero σ).2 c₀
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, aux_sym_10744 4 E θ a' b₀ ≠ 0 := by
    obtain ⟨b, o⟩ := Function.ne_iff.1 (aux_sym_5355.sg.aux_ne_zero_lem_1108 (m := 4) (by decide) four_ne_zero (aux_sym_152 a'))
    refine ⟨b, fun z => o ?_⟩
    rw [aux_sym_2264.aux_eq_lem_931 aux_sym_5355, z, map_zero, mul_zero, Pi.zero_apply]
  have e₀ : e (aux_sym_10744 4 E θ a' b₀) ≠ 0 := (map_ne_zero e).2 hb₀
  have hw (b) : γ (aux_sym_10744 4 E θ a b) = γ (aux_sym_10744 4 E θ a b₀) / aux_sym_10744 4 E θ a' b₀ * aux_sym_10744 4 E θ a' b := by
    refine e.injective ?_
    rw [map_mul, map_div₀, div_mul_eq_mul_div, eq_div_iff e₀]
    refine mul_left_cancel₀ h_step_21984 ?_
    linear_combination e (aux_sym_10744 4 E θ a' b₀) * key b - e (aux_sym_10744 4 E θ a' b) * key b₀
  obtain ⟨c', hc'⟩ := red γ _ a a' f hw
  have z : (n : F) ≠ 0 := fun h0 => hn ((CharP.cast_eq_zero_iff F p n).1 h0)
  have o : n • ((a : aux_sym_9092 (Fin g) ⧸ AuxStruct291 (Fin g)) - a') = 0 := by
    rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact hna
  exact QuotientAddGroup.eq_iff_sub_mem.1
    (aux_sym_11009.inj h_step_15555 (aux_ne_zero_lem_249 (F := F) t) h_step_34343 prim' z o (c := c') (funext fun b => hc' b))

end AuxNs4304.AuxNs98
