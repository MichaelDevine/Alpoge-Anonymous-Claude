import Proofs.Matrix.MatrixDetRingHom45

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.C.AuxNs6089
open Matrix Finset Filter Topology aux_sym_6671 aux_sym_6671.aux_sym_7961 aux_sym_6671.aux_sym_7961.P
open aux_sym_2962 (AuxStruct76)
open AuxNs6498 (aux_decl_38)
open aux_sym_4702 (aux_sym_4014 aux_sym_6157 AuxNs895 Is)
variable {D : AuxStruct54} {K : AuxStruct76 D} {μ : aux_sym_601 K} {T : aux_sym_6157} {o : AuxNs895 T D} {C : D.AuxNs171} {m : T.aux_sym_6412} {ψ : T.F →+* μ.M}
  (hm : Is o 1 C 3 m) (aux_sym_3262 : aux_decl_878 μ o m ψ)
local notation "w243174" => algebraMap ℂ (aux_sym_601.M μ)
include hm aux_sym_3262

theorem aux_sym_7136 (cn : aux_sym_10665.auxDef_10560) {u : T.R} (aux_sym_1959 : u ∈ T.aux_sym_35 m.Γ) {j : ℕ} (du : T.aux_sym_235 j u) {U : μ.M} (hu : aux_sym_10258 μ (aux_sym_3821 o u) U) {f : T.F}
    (fx : ∀ g ∈ m.Γ, ∀ π, μ.AuxNs1905 (o.mat g) π → π (ψ f) = ψ f) (h : U * ψ f ∈ aux_sym_5412 μ) :
    ∃ Φ ∈ T.aux_sym_35 m.Γ, T.aux_sym_235 j Φ ∧ T.φ f * T.ι u = T.ι Φ := by
  obtain ⟨G, hG, aux_sym_6553⟩ := h
  have aux_sym_4243 : D.AuxStruct153 3 (T.k * j) G := ⟨hG, fun γ k y hy => by
    obtain ⟨g, hg⟩ := (o.inj.2 _).2 (aux_sym_7922.aux_exists_lem_302 k)
    have aux_sym_7426 : g ∈ m.Γ := (hm.aux_sym_5807 g).2 ⟨γ, k, by rw [Matrix.one_mul, Matrix.mul_one]; exact hg⟩
    obtain ⟨π₀, p₀, -⟩ := (aux_lem_21571 T).2.1 g
    obtain ⟨π, p, -⟩ := aux_sym_3262.pull g π₀ p₀
    obtain ⟨J, hj⟩ := aux_sym_10258.ex μ (aux_sym_10665.P.mem_of_complex_lem_2 cn (aux_decl_38 (o.mat g)))
    have pl : ∀ {f a}, aux_sym_10258 μ f a → aux_sym_10258 μ (fun y => f (aux_sym_4062 (o.mat g) *ᵥ y)) (π a) := fun h y hy =>
      have y' := (aux_lem_13621 o g).2.2.2 y hy
      have mm := ((p _).2 y hy).1.2 (h _ y').1
      ⟨mm, (((p _).2 y hy).2 mm).trans (h _ y').2⟩
    have e : π U = U * J ^ (T.k * j) := (pl hu).eq (hu.mul (hj.pow _)) fun y hy =>
      (aux_eq_lem_8757 g du hy).symm.trans (by rw [aux_sym_1959 g⁻¹ (inv_mem aux_sym_7426)])
    have v := (pl aux_sym_6553 y hy).2
    rw [map_mul, e, fx g aux_sym_7426 π p, mul_right_comm, (aux_sym_6553.mul (hj.pow _) y hy).2] at v
    have a1 : aux_sym_47 γ y = aux_sym_4062 (o.mat g) *ᵥ y := by rw [hg]; exact (aux_sym_7922.aux_eq_lem_2869 γ y).symm
    have a2 : γ.1.map (Int.cast : ℤ → ℂ) = aux_decl_38 (o.mat g) := by rw [hg]; exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
    rw [a1, a2]
    exact v.symm.trans (mul_comm _ _)⟩
  obtain ⟨l, c, g, hg, e⟩ := (o.aux_sym_4243 3 j G three_pos).1 aux_sym_4243
  obtain ⟨j', A, B, dA, h_step_10505, q⟩ := (T.aux_sym_1453 _).1 ⟨f, rfl⟩
  by_cases aux_sym_9577 : B = 0
  · exact ⟨0, fun _ _ => map_zero _, aux_lem_5361 j, by rw [q, aux_sym_9577, map_zero, div_zero, zero_mul]⟩
  have aux_sym_3389 : T.ι B ≠ 0 := (map_ne_zero_iff _ aux_injective_lem_259).2 aux_sym_9577
  have q' : T.φ f * T.ι B = T.ι A := by rw [q]; exact div_mul_cancel₀ _ aux_sym_3389
  obtain ⟨A', hA⟩ := aux_sym_10258.ex μ (aux_mem_lem_2616 o (j := j') dA)
  obtain ⟨B', hB⟩ := aux_sym_10258.ex μ (aux_mem_lem_2616 o (j := j') h_step_10505)
  have fr := aux_sym_4111 aux_sym_3262 (j := j') dA h_step_10505 q' hA hB
  obtain ⟨r, hr⟩ := aux_decl_209 T.ev T.ind (u * A) (fun i => g i * B) c fun x => by
    have hy := aux_mem_lem_2167 o x
    obtain ⟨s, hs⟩ := complex_eq_lem_545 o x
    have v := (aux_sym_6553.mul hB _ hy).2
    rw [mul_assoc, fr, (hu.aux_sym_3805 hA _ hy).2, hs (aux_lem_20664 du (j' := j') dA)] at v
    refine mul_left_cancel₀ (pow_ne_zero (j + j') s.ne_zero) (v.trans ?_)
    show G (o.pr x) * aux_sym_3821 o B (o.pr x) = _
    rw [e _ hy, sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← hs (aux_lem_20664 (hg i).1 (j' := j') h_step_10505), aux_eq_lem_1122, mul_assoc]
    rfl
  refine ⟨∑ i, r i • g i, fun γ k => ?_, fun s x => ?_, mul_right_cancel₀ aux_sym_3389 ?_⟩
  · obtain ⟨β, b, e⟩ := aux_sym_3262.aux_sym_5807 γ k
    simp only [map_sum, map_smul, fun i => (hg i).2 γ β b e]
  · have := fun i => (hg i).1 s x
    simp only at this ⊢
    simp only [map_sum, map_smul, this, mul_sum, mul_smul_comm]
  · rw [mul_right_comm, q', ← map_mul, ← map_mul, mul_comm A, ← hr, sum_mul]
    simp only [smul_mul_assoc]

theorem aux_sym_6674 (aux_sym_5355 : aux_sym_298.auxDef_229) (aux_sym_4629 : complexDef_246) {n : ℕ} (a : AuxStruct245 m n) (c : aux_sym_7961.AuxNs165 μ n) {x : T.X} (aux_sym_3354 : a.AuxStruct101 x) (hc : ∀ b, ψ (a.t b) = c.t b) :
    ∃ U ∈ aux_sym_5412 μ, aux_sym_10258 μ (aux_sym_3821 o (m.z (a.I 0) * m.J a.I)) U ∧ ∀ w b k, w.length ≤ 3 → aux_sym_4191 (aux_sym_5412 μ) U (6 * n + 8) (c.row w b k) := by
  obtain rfl : n = K.N := a.hn.trans (o.can.2.trans (aux_sym_8303.aux_eq_lem_1632 K).symm)
  obtain ⟨t, -, ht⟩ := aux_sym_4629 T D o C m hm K a.hn
  choose Z aux_sym_5944 using fun i : Fin (K.N + 1) => aux_sym_10258.ex μ (aux_mem_lem_2616 o (m.aux_sym_7014 (a.I (i.cast (congrArg (· + 1) a.hn)))))
  have aux_sym_10016 := AuxNs64.P.aux_lem_23440 (m := m) a.I
  obtain ⟨J, aux_sym_5952⟩ := aux_sym_10258.ex μ (aux_mem_lem_2616 o aux_sym_10016)
  have aux_sym_7081 : ∀ i, Z i ∈ aux_sym_5412 μ := fun i => ⟨_, aux_mem_lem_2616 o (m.aux_sym_7014 _), aux_sym_5944 i⟩
  have aux_sym_9735 : J ∈ aux_sym_5412 μ := ⟨_, aux_mem_lem_2616 o aux_sym_10016, aux_sym_5952⟩
  have e : J = aux_sym_2996 t * aux_sym_9497 Z ^ T.k := aux_sym_5952.eq ((aux_sym_10258.const t).mul ((aux_sym_10258.aux_decl_357 aux_sym_5944).pow _)) (ht a.I)
  have z0 : m.z (a.I 0) ≠ 0 := fun z => aux_sym_3354 (by rw [z, zero_mul, map_zero])
  have aux_sym_9445 : ∀ b : Fin K.N, Z b.succ = c.t b * Z 0 := fun b => hc b ▸ (aux_sym_4111 aux_sym_3262 (m.aux_sym_7014 (a.I (b.cast a.hn).succ)) (m.aux_sym_7014 (a.I 0))
    (by rw [(a.ht b).1, div_mul_cancel₀ _ ((map_ne_zero_iff _ aux_injective_lem_259).2 z0)]) (aux_sym_5944 b.succ) (aux_sym_5944 0)).symm
  have aux_sym_2578 := mul_mem (aux_sym_7081 0) aux_sym_9735
  have t1 : ∀ b, aux_sym_4191 (aux_sym_5412 μ) (Z 0 * J) 1 (c.t b) := fun b => by
    rw [aux_sym_4191, pow_one, mul_comm, ← mul_assoc, ← aux_sym_9445]; exact mul_mem (aux_sym_7081 _) aux_sym_9735
  have t2 := fun x b => (t1 b).aux_sym_1508 (μ.ξ x) aux_sym_2578 (mem_of_complex_lem_143 aux_sym_5355 x)
  have aux_sym_6643 := (isUnit_det_of_left_inverse (aux_eq_lem_6195 c)).ne_zero
  have d1 : aux_sym_4191 (aux_sym_5412 μ) (Z 0 * J) 1 (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det⁻¹ := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero T.kpos.ne'
    have w : aux_sym_9497 Z * (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det⁻¹ = Z 0 ^ (K.N + 1) := by
      rw [aux_sym_9497, aux_lem_10752 (fun p => μ.ξ (K.Bᵀ p)) Z _ aux_sym_9445, mul_inv_cancel_right₀ aux_sym_6643]
    rw [hk, pow_succ] at e
    rw [aux_sym_4191, pow_one, e, ← mul_assoc (aux_sym_2996 t), ← mul_assoc (Z 0), mul_assoc _ (aux_sym_9497 Z), w]
    exact mul_mem (mul_mem (aux_sym_7081 0) (mul_mem (mem_of_complex_lem_65 t) (pow_mem (aux_mem_lem_1954 aux_sym_5355 aux_sym_7081) k))) (pow_mem (aux_sym_7081 0) _)
  have aux_sym_3308 : ∀ b p, aux_sym_4191 (aux_sym_5412 μ) (Z 0 * J) (1 + K.N * (1 + 1)) (c.δ b (μ.v p)) := fun b p => by
    have := congrFun₂ (inv_eq_left_inv (aux_eq_lem_6195 c)) b p
    rw [Matrix.inv_def, Ring.inverse_eq_inv'] at this
    exact (this.subst (motive := aux_sym_4191 (aux_sym_5412 μ) (Z 0 * J) (1 + K.N * (1 + 1)))
      (d1.mul (aux_sym_4191.aux_decl_76 aux_sym_2578 (A := of fun p j => μ.ξ (K.Bᵀ p) (c.t j)) (fun p j => t2 _ j) b p)) :)
  have aux_sym_7274 : ∀ (w : List (Fin K.N)) b k, aux_sym_4191 (aux_sym_5412 μ) (Z 0 * J) (2 + w.length * (2 * K.N + 2)) (c.row w b k) := fun w b k => by
    induction w with
    | nil => exact (t2 _ b).mono aux_sym_2578 (by simp)
    | cons i w ih =>
      show aux_sym_4191 _ _ _ (c.δ i (c.row w b k))
      rw [c.sp]
      exact aux_sym_4191.aux_sym_39 fun p _ => ((aux_sym_3308 i p).mul (ih.aux_sym_1508 (μ.ξ _) aux_sym_2578 (mem_of_complex_lem_143 aux_sym_5355 _))).mono aux_sym_2578 (by rw [List.length_cons]; ring_nf; omega)
  exact ⟨_, aux_sym_2578, aux_sym_10258.aux_sym_3805 (F := m.z (a.I 0)) (aux_sym_5944 0) aux_sym_5952, fun w b k l => (aux_sym_7274 w b k).mono aux_sym_2578
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ l) 2).trans (by omega))⟩
omit hm aux_sym_3262

theorem aux_sym_877 (cn : aux_sym_10665.auxDef_10560) (aux_sym_5355 : aux_sym_298.auxDef_229) (ge : aux_sym_6671.aux_sym_7961.aux_sym_8992) (ta : auxDef_8584) (aux_sym_4629 : complexDef_246) (aux_sym_5736 : auxDef_12215) (F : ℕ → ℕ) (aux_sym_8744 : AuxStruct114 F) : auxDef_3024 F := by
  have aux_sym_1126 : auxDef_2714 fun {T D} o m R s E₀ _ μ ψ a c => ∃ (S : Subfield μ.M) (U : μ.M) (n : ℕ) (L : Subring T.F) (P : aux_sym_6279 L s.N s.m)
      (𝓔 : Matrix (Fin s.N) (Fin D.n) μ.M), U ∈ aux_sym_5412 μ ∧ (n * R ≤ F R ∧ n + n ≤ F R) ∧ Real c P (ψ.comp L.subtype) 𝓔 ∧
      (∀ f, ψ.comp L.subtype f ∈ S) ∧ (∀ i j, (𝓔 * (aux_sym_9261 D.L μ.M)⁻¹ * 𝓔ᵀ) i j ∈ S) ∧ (∀ i j, (aux_sym_9261 D.L μ.M)⁻¹ i j ∈ aux_sym_5412 μ) ∧
      (∀ w b k, w.length ≤ 3 → aux_sym_4191 (aux_sym_5412 μ) U n (c.row w b k)) ∧
      (∀ l (H : aux_sym_7836.AuxNs4060 s.N l) ν 𝒬, AuxStruct242 s H ν 𝒬 → ∃ τ, AuxNs2181 τ (ψ.comp L.subtype) 𝓔 𝒬 E₀) ∧
      ∀ z ∈ S, ∀ e ≤ F R, aux_sym_4191 (aux_sym_5412 μ) U e z → ∃ f, ψ f = z ∧ aux_sym_9773 (F R) m a (fun _ => True) f := by
    intro T D o C m hm R s E₀ K μ ψ a c aux_sym_10448 aux_sym_3597 aux_sym_3262 ⟨x, aux_sym_3354⟩ hc aux_sym_5923
    obtain ⟨L, ε, h1, -⟩ := (aux_lem_21571 T).1 m.Γ x
    have hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z := fun f => ⟨fun h => ⟨_, (h1 _ _).2 ⟨h, rfl⟩⟩, fun ⟨_, v⟩ => ((h1 _ _).1 v).fst⟩
    obtain ⟨P, 𝓔, ok, -, re⟩ := ge T D o m K μ ψ _ a c x L aux_sym_3262 hc aux_sym_5923 aux_sym_3354 hL s E₀ aux_sym_3597
    obtain ⟨U, aux_sym_2578, hU, aux_sym_8154⟩ := aux_sym_6674 hm aux_sym_3262 aux_sym_5355 aux_sym_4629 a c aux_sym_3354 fun b => (hc b).1
    have aux_sym_2926 := aux_sym_4440 aux_sym_10448.2.1.1.1 (a.hn.trans_le aux_sym_10448.2.1.1.2.2.2.1)
    have hφ : ∀ f, ψ.comp L.subtype f ∈ Subfield.closure (Set.range (ψ.comp L.subtype)) := fun f => Subfield.subset_closure ⟨f, rfl⟩
    refine ⟨_, U, _, L, P, 𝓔, aux_sym_2578, ⟨aux_sym_2926.1.trans (aux_sym_8744.le R), aux_sym_2926.2.trans (aux_sym_8744.le R)⟩, re, hφ, fun i j => ?_, fun i j => ?_, aux_sym_8154,
      fun l H ν 𝒬 sh => ta D s l H ν 𝒬 E₀ sh aux_sym_3597 T o m K μ ψ a c x L P 𝓔 aux_sym_3262 aux_sym_5923 aux_sym_3354 hL ok re, fun z hz e le p => ?_⟩
    · rw [← inv_eq_left_inv (aux_sym_5736 D K μ _ c _ L P _ 𝓔 re).1]
      exact inv_mem' _ (fun i j => hφ (P.c i * P.c j).trace) i j
    · obtain ⟨z, hz⟩ := inv_mem' (algebraMap ℂ μ.M).fieldRange (A := aux_sym_9261 D.L μ.M) (fun i j => intCast_mem _ (D.L.c i * D.L.c j).trace) i j
      rw [← hz]; exact mem_of_complex_lem_65 z
    obtain ⟨f, rfl⟩ : z ∈ ψ.fieldRange := Subfield.closure_le.2 (by rintro _ ⟨f, rfl⟩; exact ⟨f.1, rfl⟩) hz
    have d := aux_lem_20664 (AuxNs64.P.aux_lem_23440 (m := m) a.I) (m.aux_sym_7014 (a.I 0))
    rw [mul_comm (m.J _)] at d
    obtain ⟨Φ, f1, f2, aux_sym_2616⟩ := aux_sym_7136 hm aux_sym_3262 cn (u := (m.z (a.I 0) * m.J a.I) ^ e)
      (fun γ k => by rw [map_pow, map_mul, aux_sym_961 _ γ k, m.aux_sym_4195 _ γ k]) (aux_lem_17953 d e) (hU.aux_lem_8890 e)
      (fun g k π q => (Subfield.closure_le (t := RingHom.eqLocusField (π : μ.M →+* μ.M) (.id _))).2 (by
        rintro _ ⟨f, rfl⟩
        obtain ⟨_, v⟩ := (hL _).1 f.2
        exact aux_eq_lem_3427 aux_sym_3262 aux_lem_21571 k q v) hz) p
    exact ⟨f, rfl, e, le, Φ, f1, trivial, f2, by rw [← map_pow]; exact aux_sym_2616⟩
  refine ⟨fun T D o C m hm R s E₀ K μ ψ a c aux_sym_10448 aux_sym_3597 aux_sym_3262 aux_sym_3354 hc aux_sym_5923 w b w' b' l l' => ?_,
    fun T D o C m hm R s E₀ K μ ψ a c aux_sym_10448 aux_sym_3597 aux_sym_3262 aux_sym_3354 hc aux_sym_5923 l H ν 𝒬 sh w b hw Q hQ e => ?_⟩ <;>
  obtain ⟨S, U, n, L, P, 𝓔, aux_sym_2578, aux_sym_2926, re, hφ, hG, hκ, aux_sym_8154, hτ, fin⟩ := aux_sym_1126 T D o C m hm R s E₀ K μ ψ a c aux_sym_10448 aux_sym_3597 aux_sym_3262 aux_sym_3354 hc aux_sym_5923
  · refine fin _ ?_ _ aux_sym_2926.2 (aux_sym_4191.aux_sym_198 (fun k => aux_sym_8154 w b k l) hκ fun k => aux_sym_8154 w' b' k l')
    have := (aux_sym_4191.aux_sym_198 (S := S.toSubring) (u := 1) (x := ψ.comp L.subtype ∘ P.aux_sym_3864 w b) (y := ψ.comp L.subtype ∘ P.aux_sym_3864 w' b')
      (fun i => .aux_decl_157 (hφ (P.aux_sym_3864 w b i))) hG fun i => .aux_decl_157 (hφ (P.aux_sym_3864 w' b' i))).aux_sym_249
    rwa [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_mulVec _ 𝓔, eq_of_ring_hom_list_lem_2 re, eq_of_ring_hom_list_lem_2 re,
      Subfield.mem_toSubring] at this
  obtain ⟨τ, hτ⟩ := hτ l H ν 𝒬 sh.toAuxStruct242
  have hR : (of fun i => c.row (w i) (b i)) = (of fun i => ψ.comp L.subtype ∘ P.aux_sym_3864 (w i) (b i)) * 𝓔 :=
    Matrix.ext fun i => congrFun (eq_of_ring_hom_list_lem_2 re _ _).symm
  refine (fin _ ?_ _ (by simpa using aux_sym_2926.1) (aux_sym_4191.aux_sym_6682 aux_sym_2578 (Int.castRingHom μ.M) (fun z => intCast_mem _ z)
    (aux_sym_4191.aux_decl_370 (B := (of fun i => c.row (w i) (b i))ᵀ) (aux_sym_4191.aux_decl_370 (A := E₀.map (algebraMap ℂ μ.M)) (fun i j => .aux_decl_157 (mem_of_complex_lem_65 (E₀ i j))) fun i j => .aux_decl_157 (hκ i j))
      fun k i => aux_sym_8154 (w i) (b i) k ((hw i).trans (by norm_num))) Q (sh.sz.2.2.2.2 Q hQ).1 e)).imp fun _ h => h.symm
  have := (aux_sym_4191.aux_sym_6682 (S := S.toSubring) (one_mem _) (ψ.comp L.subtype) hφ (aux_sym_4191.aux_decl_370 (B := (of fun i => ψ.comp L.subtype ∘ P.aux_sym_3864 (w i) (b i))ᵀ)
    (fun i j => .aux_decl_157 (hG i j)) fun k i => .aux_decl_157 (hφ (P.aux_sym_3864 (w i) (b i) k))) (τ Q) le_rfl e).aux_sym_249
  show (aux_sym_6682 _ _ Q).coeff e ∈ S
  rw [Matrix.mul_assoc (E₀.map _), aux_eq_lem_12757 (Int.castRingHom μ.M), ← hτ Q hQ, ← aux_eq_lem_12757, hR, transpose_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  exact this
end aux_sym_4729.C.AuxNs6089
