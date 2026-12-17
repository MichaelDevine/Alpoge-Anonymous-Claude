import Proofs.MvPolynomial.MvpolyPolyMatrixDefs6
import Proofs.Matrix.MatrixSubgroupComplex13

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.AuxStruct292
open Matrix Complex Filter Topology aux_sym_6671.aux_sym_2962.Ab
open aux_sym_10665 (aux_sym_364)
open aux_sym_10665.P (aux_sym_9938 aux_sym_10662)
open aux_sym_298.aux_sym_9507 (aux_lem_7335)
variable {D : AuxStruct54} {K : AuxStruct76 D} (H : aux_sym_10496) (lv : F.aux_sym_3085) (aux_sym_9982 : AuxStruct23.auxDef_13616) (bs : aux_sym_2288) {k w r N M : ℕ} {x y : aux_sym_3583 D.n ℝ} {c d : aux_sym_8668 D}
  {β γ : aux_sym_5527 D.n} {e : aux_sym_5046 D.n ℝ} {θ : aux_sym_3583 D.n ℝ → Fin r → ℂ} {a a' g : aux_sym_5046 D.n ℚ} {f f' : aux_sym_6710 D}

theorem aux_sym_10111 (v : M ∣ N) : D.aux_sym_5807 N ≤ D.aux_sym_5807 M :=
  Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 v).trans (h.2 i j)⟩
theorem aux_lem_5041 (v : M ∣ N) (m : D.AuxStruct153 M w f) : D.AuxStruct153 N w f := ⟨m.1, fun γ h => m.2 γ (aux_sym_10111 v h)⟩
theorem aux_lem_23664 (β γ : aux_sym_5527 D.n) : aux_sym_5088 (β * γ) = aux_sym_5088 β * aux_sym_5088 γ := L.aux_eq_lem_4990 β γ
def aux_sym_7490 (K : AuxStruct76 D) (k : ℕ) (θ : aux_sym_3583 D.n ℝ → Fin r → ℂ) (c : aux_sym_8668 D) (N : ℕ) (d : aux_sym_8668 D) : Prop := d.σ = c.σ ∧ K.aux_sym_733 d k θ θ ∧
  ∀ w f f', k ∣ w → aux_sym_9784 D w f → D.AuxStruct153 N w f' → K.J c w f f' → K.J d w f f'
def aux_sym_96 (K : AuxStruct76 D) (k : ℕ) (c : aux_sym_8668 D) (N : ℕ) (g a : aux_sym_5046 D.n ℚ) : Prop := aux_sym_9710 D a ∧
  ∀ w f f', k ∣ w → aux_sym_9784 D w f → D.AuxStruct153 N w f' → K.J c w f f' → K.J c w (aux_sym_120 D (aux_sym_4062 g) w f) (aux_sym_120 D (aux_sym_4062 a) w f')
theorem aux_sym_96.le (v : M ∣ N) (h : aux_sym_96 K k c N g a) : aux_sym_96 K k c M g a := ⟨h.1, fun w f f' p q m => h.2 w f f' p q (aux_lem_5041 v m)⟩

theorem inj (aux_sym_1889 : submoduleDef_111 D e) (q : aux_sym_9710 D a) (q' : aux_sym_9710 D a') (h : e.map ofReal * aux_decl_38 D a = e.map ofReal * aux_decl_38 D a') : a = a' := by
  replace h : e * aux_sym_4062 a = e * aux_sym_4062 a' := Matrix.map_injective ofReal_injective
    ((Matrix.map_mul (f := ofRealHom)).trans (h.trans (Matrix.map_mul (f := ofRealHom)).symm))
  refine Matrix.map_injective (Rat.cast_injective (α := ℝ)) (Matrix.ext fun i j => ?_)
  obtain ⟨u, hu⟩ : ∃ u, u = aux_sym_4062 a *ᵥ aux_sym_8218 (Pi.single j 1) - aux_sym_4062 a' *ᵥ aux_sym_8218 (Pi.single j 1) := ⟨_, rfl⟩
  have z : ∀ y ∈ D.X, ad D.L ℝ y *ᵥ u = 0 := fun y hy => by
    have := (aux_sym_1889.2 u).2 y hy
    rwa [show e *ᵥ u = 0 by rw [hu, mulVec_sub, mulVec_mulVec, mulVec_mulVec, h, sub_self], sub_zero] at this
  have aux_sym_1952 : u = aux_sym_8218 (a *ᵥ Pi.single j 1 - a' *ᵥ Pi.single j 1) := by
    rw [hu, L.eq_of_matrix_lem_481, L.eq_of_matrix_lem_481]
    exact funext fun _ => (Rat.cast_sub _ _).symm
  have key : ∀ b, aux_sym_9710 D b → ∀ v, (aux_sym_4062 b *ᵥ v) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ u = v ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ u := fun b p v => by
    have : aux_sym_4062 b *ᵥ u = u := by rw [aux_sym_1952, L.eq_of_matrix_lem_481, p.2 _ (aux_sym_1952 ▸ z)]
    conv_rhs => rw [← L.aux_sym_10576.aux_sym_9261 (aux_sym_2962.K.aux_lem_963 p.1).1.2 (aux_sym_2962.K.aux_eq_lem_15113 p.1), ← mulVec_mulVec, this, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose]
  have u0 : u = 0 := by_contra fun n => (D.mem.2.dotProduct_mulVec_pos n).ne' (by
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, z _ aux_sym_10665.P.aux_sym_4150,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, neg_eq_zero]
    nth_rw 1 [hu]
    rw [sub_dotProduct, key a q, key a' q', sub_self])
  have := congrFun (aux_sym_1952.symm.trans u0) i
  simpa [aux_sym_8218, sub_eq_zero] using this

include H
theorem aux_iff_lem_1828 (m : γ ∈ D.aux_sym_5807 N) (hy : y ∈ D.X) :
    f (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ w * f y ↔ aux_sym_10665.aux_sym_120 D γ w f y = f y :=
  (mul_comm (f y) _ ▸ div_eq_iff (pow_ne_zero w (aux_sym_10665.P.aux_sym_8275 H.cn (aux_lem_7335 m) hy).1)).symm
theorem aux_eq_lem_15468 (q : aux_sym_9710 D a') (hx : x ∈ D.X) : aux_sym_120 D (aux_sym_4062 a') w (aux_sym_120 D (aux_sym_4062 a) w f) x = aux_sym_120 D (aux_sym_4062 (a * a')) w f x := by
  rw [aux_sym_2962.K.aux_eq_lem_12420 H.cn _ (aux_sym_5026 H q) hx, L.aux_eq_lem_15563]
theorem aux_sym_6825 (q : aux_sym_9710 D a) (q' : aux_sym_9710 D a') : aux_sym_9710 D (a * a') := ((H.el D).2.1 a q).2.2.1 a' q'
include aux_sym_9982 in
theorem aux_lem_18602 (aux_sym_3759 : 0 < N) (m : D.AuxStruct153 N w f) : aux_sym_9784 D w f := by
  obtain ⟨Δ, a1, a2, a3⟩ := aux_sym_2962.K.aux_lem_184 (Γ := D.aux_sym_5807 N) (Λ := D.aux_sym_5807 3) fun z => ((aux_sym_9982 D).1 _ aux_sym_3759).2.index_ne_zero
    (Subgroup.relIndex_eq_zero_of_le_right ((aux_sym_9982 D).1 3 three_pos).1 z)
  refine ⟨m.1, (a1.image fun γ (y : D.X) => aux_sym_10665.aux_sym_120 D γ w f y).subset ?_⟩
  rintro _ ⟨γ, b, rfl⟩
  obtain ⟨δ, aux_sym_8407, aux_sym_6691⟩ := a3 γ b
  refine ⟨δ, aux_sym_8407, funext fun y => (aux_eq_lem_7091 (fun x hx => (aux_iff_lem_1828 H aux_sym_6691 hx).1 (m.2 _ aux_sym_6691 x hx)) (a2 aux_sym_8407) y.2).symm.trans ?_⟩
  rw [aux_sym_7718 H.cn (a2 aux_sym_8407) y.2, inv_mul_cancel_right]
include lv
theorem mem_of_complex_lem_195 {r : ℕ} {ξ η : aux_sym_3583 D.n ℝ → Fin r → ℂ} (B : AuxStruct50 N w η) (v : 3 ∣ N) (s : d.σ = c.σ) (p : d.y = c.y) (aux_sym_7980 : K.aux_sym_733 c w ξ η)
    (aux_sym_1282 : K.aux_sym_733 d w ξ η) (m : β ∈ D.aux_sym_5807 3) (z : d.y' = aux_sym_47 β c.y') : β ∈ D.aux_sym_5807 N := by
  obtain ⟨⟨_, b, -⟩, -⟩ := B
  have s0 := pow_ne_zero w d.ok.2.2.2.1
  obtain ⟨γ, n, t⟩ := (b.sep _ c.ok.2.1 _ d.ok.2.1).1 ⟨c.s ^ w / d.s ^ w, div_ne_zero (pow_ne_zero w c.ok.2.2.2.1) s0,
    funext fun i => mul_left_cancel₀ s0 (by
      rw [← (aux_sym_10603 H (aux_sym_1282 i)).2.2.1, s, p, (aux_sym_10603 H (aux_sym_7980 i)).2.2.1, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ s0])⟩
  have := aux_sym_10665.P.aux_decl_202 lv dvd_rfl c.ok.2.1 ⟨β⁻¹ * γ, mul_mem (inv_mem m) (aux_sym_10111 v n)⟩ (by rw [aux_sym_10662, ← t, z, aux_sym_3653])
  rwa [inv_mul_eq_one.1 (congrArg Subtype.val this)]

variable (B : AuxStruct50 3 k θ) (aux_sym_1889 : submoduleDef_111 D e)
include B
include aux_sym_9982 K in
theorem aux_lem_12434 (q : aux_sym_9710 D a) (aux_sym_3759 : 0 < N) : ∃ d, 0 < d ∧ ∀ w f, k ∣ w → D.AuxStruct153 N w f → D.AuxStruct153 (N * d) w (aux_sym_120 D (aux_sym_4062 a) w f) := by
  obtain ⟨d, d0, h⟩ := aux_sym_2962.K.conj H.cn lv q.1
  refine ⟨d, d0, fun w f v m => ⟨(aux_lem_6940 (K := K) H B v (aux_lem_18602 H aux_sym_9982 aux_sym_3759 m) q).1, fun γ n y hy => (aux_iff_lem_1828 H n hy).2 ?_⟩⟩
  obtain ⟨β, b, z⟩ := h N γ n
  rw [aux_sym_2962.K.aux_eq_lem_1690, aux_sym_2962.K.aux_eq_lem_12420 H.cn _ (aux_sym_2962.K.aux_lem_27576 H.cn n) hy, ← z, ← aux_sym_2962.K.aux_eq_lem_12420 H.cn _ (aux_sym_5026 H q) hy, ← aux_sym_2962.K.aux_eq_lem_1690]
  exact congrArg (· / _) ((aux_iff_lem_1828 H b ((aux_sym_5026 H q).2 y hy)).1 (m.2 β b _ ((aux_sym_5026 H q).2 y hy)))
include aux_sym_1889
include K in
theorem aux_lem_29915 (c : aux_sym_8668 D) (q : aux_sym_9710 D a) (q' : aux_sym_9710 D a') (hx : x ∈ D.X)
    (h : ∀ i, aux_sym_120 D (aux_sym_4062 a) k (θ · i) =ᶠ[𝓝[D.X] x] aux_sym_120 D (aux_sym_4062 a') k (θ · i)) : ∃ β ∈ D.aux_sym_5807 3, a = aux_sym_5088 β * a' ∧
      ∀ N w r (η : aux_sym_3583 D.n ℝ → Fin r → ℂ), AuxStruct50 N w η → 3 ∣ N →
        (∀ i, aux_sym_120 D (aux_sym_4062 a) w (η · i) =ᶠ[𝓝[D.X] x] aux_sym_120 D (aux_sym_4062 a') w (η · i)) → β ∈ D.aux_sym_5807 N := by
  obtain ⟨m, m1, aux_sym_1112, -, aux_sym_3185, -, aux_sym_4723⟩ := aux_sym_8472 K H c q hx
  obtain ⟨n, n1, aux_sym_6544, -, aux_sym_9071, -, aux_sym_6223⟩ := aux_sym_8472 K H c q' hx
  have p : ∀ w f, f ∈ D.aux_sym_4913 → aux_sym_120 D (aux_sym_4062 a) w f =ᶠ[𝓝[D.X] x] aux_sym_120 D (aux_sym_4062 a') w f →
      K.J n w (aux_sym_120 D (aux_sym_4062 a') w f) f ∧ K.J m w (aux_sym_120 D (aux_sym_4062 a') w f) f := fun w f z y => ⟨aux_sym_6223 w f (aux_sym_5811 H z ((aux_sym_5026 H q').2 x hx)),
    (nhds_iff_lem K H.aux_sym_7353 (aux_sym_4723 w f (aux_sym_5811 H z ((aux_sym_5026 H q).2 x hx)))).2 (aux_sym_1112 ▸ y)⟩
  obtain ⟨β, aux_sym_8407, aux_sym_6691, aux_sym_5404, -⟩ := complex_iff_lem_26 H B aux_sym_1889 (η := complexDef_94 D a' k θ) (fun i => (p _ _ (B.2.2.1 i).1 (h i)).1) (m1.trans n1.symm)
    (aux_sym_1112.trans aux_sym_6544.symm) fun i => (p _ _ (B.2.2.1 i).1 (h i)).2
  have aux_sym_1492 := aux_sym_6825 H (aux_lem_32371 H aux_sym_8407) q'
  exact ⟨β, aux_sym_8407, inj aux_sym_1889 q aux_sym_1492 (by rw [← aux_sym_8398 K H c aux_sym_1889 q, ← aux_sym_8398 K H c aux_sym_1889 aux_sym_1492, aux_eq_lem_12289, aux_eq_lem_8680, ← aux_sym_3185, ← aux_sym_9071, aux_sym_5404 n1]),
    fun N w r η C v h => mem_of_complex_lem_195 H lv (ξ := complexDef_94 D a' w η) C v (m1.trans n1.symm) (aux_sym_1112.trans aux_sym_6544.symm)
      (fun i => (p _ _ (C.2.2.1 i).1 (h i)).1) (fun i => (p _ _ (C.2.2.1 i).1 (h i)).2) aux_sym_8407 aux_sym_6691⟩
include bs aux_sym_9982
variable (aux_sym_7980 : K.aux_sym_733 c k θ θ) (t : aux_sym_953 c.σ (K.aux_sym_733 · k θ θ)) (aux_sym_3759 : 0 < N) (v : 3 ∣ N)
include aux_sym_7980 t aux_sym_3759 v
theorem aux_decl_321 (q : aux_sym_9710 D a) (q' : aux_sym_9710 D a') (h : ∀ w f f', k ∣ w → aux_sym_9784 D w f → D.AuxStruct153 N w f' → K.J c w f f' →
    ∃ F, K.J d w F (aux_sym_120 D (aux_sym_4062 a) w f') ∧ K.J d w F (aux_sym_120 D (aux_sym_4062 a') w f')) : ∃ β ∈ D.aux_sym_5807 N, a = aux_sym_5088 β * a' := by
  have p : ∀ w f', k ∣ w → D.AuxStruct153 N w f' → aux_sym_120 D (aux_sym_4062 a) w f' =ᶠ[𝓝[D.X] d.y'] aux_sym_120 D (aux_sym_4062 a') w f' := fun w f' u m => by
    obtain ⟨f, z, -⟩ := aux_decl_44 H B aux_sym_7980 t (ι := Unit) (fun _ => u) fun _ => aux_lem_18602 H aux_sym_9982 aux_sym_3759 m
    obtain ⟨F, j, j'⟩ := h w _ f' u (z ()).1 m (z ()).2
    exact ((aux_sym_10603 H j).2.2.2 _).1 j'
  obtain ⟨β, -, b, z⟩ := aux_lem_29915 (K := K) H lv B aux_sym_1889 c q q' d.ok.2.1 fun i => p _ _ dvd_rfl (aux_lem_5041 v (B.2.2.1 i))
  obtain ⟨j, r, η, C⟩ := bs D N k aux_sym_3759 v B.2.1
  exact ⟨β, z _ _ _ η C v fun i => p _ _ (dvd_mul_right k j) (C.2.2.1 i), b⟩
theorem aux_eq_lem_15129 (h : aux_sym_96 K k c N g a) (h' : aux_sym_96 K k c N g a') : ∃ β ∈ D.aux_sym_5807 N, a = aux_sym_5088 β * a' :=
  aux_decl_321 H lv aux_sym_9982 bs B aux_sym_1889 aux_sym_7980 t aux_sym_3759 v h.1 h'.1 fun w f f' p q m j => ⟨_, h.2 w f f' p q m j, h'.2 w f f' p q m j⟩
theorem aux_sym_1814 (hx : x ∈ D.X) : (∃ d, aux_sym_7490 K k θ c N d ∧ d.y = x) ∧ ∃ d, aux_sym_7490 K k θ c N d ∧ d.y' = x := by
  obtain ⟨j, r, η, C⟩ := bs D N k aux_sym_3759 v B.2.1
  have R := fun i => aux_lem_18602 H aux_sym_9982 aux_sym_3759 (C.2.2.1 i)
  obtain ⟨ξ, x1, aux_sym_9368⟩ := aux_decl_44 H B aux_sym_7980 t (fun _ => dvd_mul_right k j) R
  have key : ∀ d : aux_sym_8668 D, d.σ = c.σ → K.aux_sym_733 d k θ θ → (∀ i, K.J d (k * j) (ξ i) (η · i)) → aux_sym_7490 K k θ c N d :=
    fun d s aux_sym_1282 p => ⟨s, aux_sym_1282, fun w f f' u m m' J => by
      obtain ⟨F, f1, f2⟩ := aux_decl_44 H B aux_sym_7980 t (w := fun o : Option (Fin r) => o.elim w fun _ => k * j)
        (f' := fun o => o.elim f' fun i => (η · i)) (Option.forall.2 ⟨u, fun _ => dvd_mul_right k j⟩)
        (Option.forall.2 ⟨aux_lem_18602 H aux_sym_9982 aux_sym_3759 m', R⟩)
      obtain ⟨d', d1, d2, d3, aux_sym_5663⟩ := f2 _ d.ok.1
      obtain ⟨β, aux_sym_8407, aux_sym_6691, -, aux_sym_9087⟩ := complex_iff_lem_26 H B aux_sym_1889 d3 (s.trans d1.symm) d2.symm aux_sym_1282
      have b := mem_of_complex_lem_195 H lv (ξ := fun y i => ξ i y) C v (s.trans d1.symm) d2.symm (fun i => aux_lem_11087 H (aux_sym_5663 (some i)) (aux_sym_4622 H
        (f1 _).1.1 (x1 i).1.1 c.ok.1 ((nhds_iff_lem K H.aux_sym_7353 (f1 (some i)).2).1 (x1 i).2)) fun _ _ => rfl) p aux_sym_8407 aux_sym_6691
      exact (aux_sym_9087 w f f' u).2 (aux_lem_11087 H (aux_sym_5663 none) (aux_sym_4622 H (f1 _).1.1 m.1 c.ok.1 ((nhds_iff_lem K H.aux_sym_7353 (f1 none).2).1 J))
        fun y hy => ((aux_iff_lem_1828 H b hy).1 (m'.2 β b y hy)).symm)⟩
  obtain ⟨η', aux_sym_2778, y2⟩ := up H B aux_sym_7980 (fun x hx => (t x hx).2) (fun _ => dvd_mul_right k j) fun i => (x1 i).1
  exact ⟨(aux_sym_9368 x hx).imp fun d h => ⟨key d h.1 h.2.2.1 h.2.2.2, h.2.1⟩, (y2 x hx).imp fun d h => ⟨key d h.1.1 h.1.2.2 fun i =>
    aux_lem_11087 H (h.2 i) (fun _ _ => rfl) (aux_sym_4622 H (aux_sym_2778 i).1.1 (R i).1 c.ok.2.1 (((aux_sym_10603 H (aux_sym_2778 i).2).2.2.2 _).1 (x1 i).2)), h.1.2.1⟩⟩

omit B aux_sym_1889 aux_sym_7980 t aux_sym_3759 v in
theorem aux_sym_6142 (aux_sym_8265 : auxDef_9343) : auxDef_11297 := by
  intro D K k r θ B e c aux_sym_1889 he aux_sym_7980 t
  classical
  have ex : ∀ N g, ∃ a, aux_sym_9710 D g → aux_sym_9710 D a ∧ (0 < N → 3 ∣ N → aux_sym_96 K k c N g a) := fun N g => by
    by_cases h : aux_sym_9710 D g ∧ 0 < N ∧ 3 ∣ N
    · obtain ⟨d, ⟨d1, d2, d3⟩, aux_sym_5663⟩ := (aux_sym_1814 H lv aux_sym_9982 bs B aux_sym_1889 aux_sym_7980 t h.2.1 h.2.2 ((aux_sym_5026 H h.1).2 _ c.ok.1)).1
      obtain ⟨a, q, -, -, p⟩ := (aux_sym_8265 D K k r θ B e c aux_sym_1889 he aux_sym_7980 t).2 g d h.1 d1 aux_sym_5663 d2
      exact ⟨a, fun _ => ⟨q, fun _ _ => ⟨q, by
        rintro _ f f' ⟨j, rfl⟩ m m' J
        exact p j f f' (d3 _ f f' (dvd_mul_right k j) m m' J)⟩⟩⟩
    · exact ⟨g, fun q => ⟨q, fun a b => (h ⟨q, a, b⟩).elim⟩⟩
  choose ν hν using ex
  have U := fun N g a a' (aux_sym_3759 : 0 < N) (v : 3 ∣ N) => aux_eq_lem_15129 (g := g) (a := a) (a' := a') H lv aux_sym_9982 bs B aux_sym_1889 aux_sym_7980 t aux_sym_3759 v
  refine ⟨ν, ⟨fun N g q => ⟨(hν N g q).1, fun N' aux_sym_3759 v u => U N g _ _ (Nat.pos_of_dvd_of_pos u aux_sym_3759) v
      (((hν N' g q).2 aux_sym_3759 (v.trans u)).le u) ((hν N g q).2 (Nat.pos_of_dvd_of_pos u aux_sym_3759) v)⟩, fun N g g' aux_sym_3759 v q q' => ?_,
    fun N aux_sym_3759 v γ m => ⟨?_, ?_⟩, fun δ p hp q z => ?_⟩,
    fun N j f f' g aux_sym_3759 v q => ((hν N g q).2 aux_sym_3759 v).2 _ f f' (dvd_mul_right k j)⟩
  · obtain ⟨d, d0, h⟩ := aux_lem_12434 (K := K) H lv aux_sym_9982 B (hν N g q).1 aux_sym_3759
    refine ⟨_, mul_pos aux_sym_3759 d0, dvd_mul_right N d, fun M M0 u => ?_⟩
    have p := (hν M g' q').2 M0 ((v.mul_right d).trans u)
    simp only [mul_assoc]
    exact U N _ _ _ aux_sym_3759 v ((hν N _ (aux_sym_6825 H q q')).2 aux_sym_3759 v) ⟨aux_sym_6825 H (hν N g q).1 p.1, fun w f f' s m m' J =>
      aux_lem_11087 H (p.2 w _ _ s (aux_lem_6940 (K := K) H B s m q) (aux_lem_5041 u (h w f' s m')) (((hν N g q).2 aux_sym_3759 v).2 w f f' s m m' J))
        (fun _ => aux_eq_lem_15468 H q') fun _ => aux_eq_lem_15468 H p.1⟩
  · have p := (hν N _ (aux_lem_32371 H m)).2 aux_sym_3759 v
    have s : ∀ i, ∀ x ∈ D.X, aux_sym_120 D (aux_sym_4062 (aux_sym_5088 γ)) k (θ · i) x = θ x i := fun i x hx => by rw [aux_eq_lem_9126, aux_eq_lem_11283 H.cn (B.2.2.1 i) m hx]
    obtain ⟨β, b, z, -⟩ := aux_lem_29915 (K := K) H lv B aux_sym_1889 c p.1 (aux_lem_32371 H m) c.ok.2.1 fun i => ((aux_sym_10603 H (p.2 _ _ _ dvd_rfl (aux_lem_3627 H B i)
      (aux_lem_5041 v (B.2.2.1 i)) (aux_sym_7980 i))).2.2.2 _).1 (aux_lem_11087 H (aux_sym_7980 i) (fun x hx => (s i x hx).symm) fun x hx => (s i x hx).symm)
    exact ⟨_, mul_mem b m, z.trans (aux_lem_23664 β γ).symm⟩
  · obtain ⟨u, u1, -, aux_sym_10939, -, h_step_45198⟩ := post K H c (aux_lem_32371 H m)
    obtain ⟨d, ⟨d1, d2, d3⟩, aux_sym_5663⟩ := (aux_sym_1814 H lv aux_sym_9982 bs B aux_sym_1889 aux_sym_7980 t aux_sym_3759 v u.ok.2.1).2
    obtain ⟨-, β, b, -, -, p⟩ := H.un D K k r θ B e u d θ aux_sym_1889 (fun i => (h_step_45198 _ _ _ (B.2.2.1 i).1).2 (aux_lem_11087 H (aux_sym_7980 i)
      (fun _ _ => rfl) fun x hx => by rw [aux_eq_lem_9126, aux_eq_lem_11283 H.cn (B.2.2.1 i) m hx])) (d1.trans u1.symm) aux_sym_5663 d2
    simp only [aux_lem_23664]
    refine ⟨β, b, U N _ _ _ aux_sym_3759 v ((hν N _ (aux_lem_32371 H b)).2 aux_sym_3759 v) ⟨aux_lem_32371 H m, ?_⟩⟩
    rintro _ f f' ⟨j, rfl⟩ n n' J
    exact (h_step_45198 _ _ _ n'.1).1 (aux_eq_lem_9126 (γ := β) ▸ (p j f f').1 (d3 _ f f' (dvd_mul_right k j) n n' J))
  obtain ⟨d, d1, rfl, d3⟩ := (t p hp).1
  have aux_sym_7719 : ∀ i j, d.σ (e i j) = e i j := d1 ▸ he
  obtain ⟨δ', q', -, p1, p2⟩ := (aux_sym_8265 D K k r θ B e d aux_sym_1889 aux_sym_7719 d3 (d1 ▸ t)).2 δ d q rfl z.symm d3
  have ch := (H.aux_sym_2 D e aux_sym_1889).2.2.1 d aux_sym_7719
  refine ⟨δ', d.h, q', d.ok.2.2.1, ch, ?_, fun N aux_sym_3759 v => ?_⟩
  · rw [show (e * aux_sym_4062 δ').map ofReal = e.map ofReal * aux_decl_38 D δ' from Matrix.map_mul (f := ofRealHom),
      show (e * aux_sym_4062 δ).map ofReal = e.map ofReal * aux_decl_38 D δ from Matrix.map_mul (f := ofRealHom), ← aux_sym_8398 K H c aux_sym_1889 q, ← aux_sym_8398 K H c aux_sym_1889 q',
      mul_assoc, ← ch, ← mul_assoc, p1, mul_assoc]
  have p := (hν N δ q).2 aux_sym_3759 v
  obtain ⟨n, n0, h⟩ := aux_lem_12434 (K := K) H lv aux_sym_9982 B p.1 aux_sym_3759
  obtain ⟨d', ⟨e1, e2, aux_sym_7858⟩, aux_sym_755⟩ := (aux_sym_1814 H lv aux_sym_9982 bs B aux_sym_1889 aux_sym_7980 t (mul_pos aux_sym_3759 n0) (v.mul_right n) hp).1
  obtain ⟨κ, aux_sym_5336, -, -, aux_sym_5555⟩ := complex_iff_lem_26 H B aux_sym_1889 d3 (e1.trans d1.symm) aux_sym_755 e2
  have aux_sym_3657 := aux_lem_32371 H aux_sym_5336
  obtain ⟨β, b, y⟩ := aux_decl_321 (d := d) H lv aux_sym_9982 bs B aux_sym_1889 aux_sym_7980 t aux_sym_3759 v (aux_sym_6825 H p.1 aux_sym_3657) (aux_sym_6825 H aux_sym_3657 q') fun w f f' s m m' J =>
    ⟨aux_sym_120 D (aux_sym_4062 δ) w f, aux_lem_11087 H ((aux_sym_5555 _ _ _ s).1 (aux_sym_7858 _ _ _ s (aux_lem_6940 (K := K) H B s m q) (h w f' s m') (p.2 w f f' s m m' J)))
      (fun _ _ => rfl) fun x hx => by rw [← aux_eq_lem_9126, aux_eq_lem_15468 H aux_sym_3657 hx], by
      obtain ⟨j, rfl⟩ := id s
      exact aux_lem_11087 H (p2 j _ _ ((aux_sym_5555 _ _ _ s).1 (aux_sym_7858 _ _ _ s m (aux_lem_5041 (dvd_mul_right N n) m') J))) (fun _ _ => rfl)
        fun x hx => by rw [← aux_eq_lem_9126, aux_eq_lem_15468 H q' hx]⟩
  exact ⟨κ, aux_sym_5336, β, b, by rw [aux_lem_23664, mul_assoc (aux_sym_5088 β), ← y, mul_assoc, show aux_sym_5088 κ * aux_sym_5088 κ⁻¹ = 1 from (L.aux_eq_lem_10532 κ).1, mul_one]⟩

omit H B aux_sym_1889 aux_sym_7980 t aux_sym_3759 v in
theorem aux_sym_969 (cn : aux_sym_10665.auxDef_10560) (aux_sym_822 : aux_sym_7375) (aux_sym_7353 : mvpolyTraceRingHomDef) (aux_sym_2 : complexEventuallyNhdsDef_17) (it : auxDef_4442) (rk : mvpolyPolyComplexDef_8) (un : auxDef_10752) (aux_sym_4565 : auxDef_10205) (aux_sym_3452 : matrixNhdsIUnionDef) (el : nhdsNormExpDef)
    (aux_sym_8265 : auxDef_9343) : auxDef_11297 := aux_sym_6142 ⟨cn, aux_sym_822, aux_sym_7353, aux_sym_2, it, rk, un, aux_sym_4565, aux_sym_3452, el⟩ lv aux_sym_9982 bs aux_sym_8265

end aux_sym_6671.aux_sym_2962.AuxStruct292
