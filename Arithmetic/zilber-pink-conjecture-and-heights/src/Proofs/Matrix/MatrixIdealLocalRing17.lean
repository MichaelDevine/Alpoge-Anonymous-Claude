import Proofs.Matrix.MatrixIdealLocalRing11
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixIdealLocalRingDefs3
import Proofs.Matrix.MatrixLocalRingPrime2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.X
open Matrix AuxStruct54 K aux_sym_6424 IsLocalRing MvPowerSeries
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct121 Over)
open aux_sym_5566.AuxNs3190 (mem_of_ring_hom_subring_lem)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L M N d : ℕ} {r : aux_sym_7723 e.toLoc} {𝔞 : aux_sym_7833 r N} {P P' Q Q' : aux_sym_3628 e}
namespace AuxNs4736
open aux_sym_6671.aux_sym_4504.X.AuxNs2994
variable (κ : AuxNs4736 e)
include κ
theorem aux_lem_13495 (aux_sym_847 : auxDef_7228 (rfl : auxDef_715 = AuxNs3010 (h_step_10426 := _) (Sₜ := _) _) e) (aux_sym_6857 : localRingRingHomDef e) (aux_sym_4711 : AuxNs2621 e) (aux_sym_7974 : aux_sym_6224 e) (f : aux_sym_2504 P 𝔞.h 𝔞.b)
    {a a' : AuxStruct121 e.w 𝒞 e.s 3} {x x'} (s : 𝔞.AuxNs57 a a' x x' P Q) : aux_sym_2504 Q (e.aux_sym_6220 𝔞.b N 𝔞.h') 𝔞.b := by
  have b := κ.aux_mem_lem_2741 aux_sym_847 f
  obtain ⟨ha, ha', m, m', z, k, z', k', rfl, rfl, ⟨F, E₀, h_step_41578, w₀⟩, ⟨F', W'⟩, l⟩ := s
  obtain ⟨d, i, I, π, R⟩ := κ.aux_sym_3555 r N 𝔞
  obtain ⟨t, ev, v⟩ := R.ex
  obtain ⟨y, Y, n, ty, -, h⟩ := R.aux_sym_8492 1 (Nat.coprime_one_left p) a ha a' ha' _ _ _ _ _ _ _ l F F'
  obtain ⟨α, _, hk, c, E, E', o, o', q⟩ := h t ev v
  let j := e.w.V.subtype.comp e.ι
  have A := (aux_iff_lem_1770.1 F).1
  have A' := (aux_iff_lem_1770.1 F').1
  have wf := κ.aux_sym_4114 r N 𝔞
  obtain ⟨g₁, m₁, q₁⟩ := aux_sym_7974 _ α _ _ hk (aux_mem_lem_2499 (L := 1) hk c (aux_lem_15787 m' (aux_lem_17792 κ.aux_lem_226 m))) (a'.fr _ _ _ o').2.1
  obtain ⟨g₂, m₂, q₂⟩ := e.fld_1150.aux_sym_9570 _ _ a ha a' ha' _ _ _ _ _ _ o o'
  obtain ⟨g₃, m₃, q₃⟩ := aux_lem_22164 (of_ring_hom_lem_133 (κ.aux_lem_8525 aux_sym_6857 b).1 (r.φ₁ ^ N)) (of_ring_hom_lem_155 (φ := r.φ₁) (κ.aux_lem_8525 aux_sym_6857 b).2 N) ℂ
    (e.w.V.subtype.comp (ev.comp i))
  have m₄ : (k.map (ev.comp i)).map e.w.V.subtype ∈ aux_sym_5566.G e.H ⊤ ⊤ := κ.aux_mem_lem_419 aux_sym_6857 (of_ring_hom_lem_48 A _) (of_ring_hom_lem_48 A (e.ι.comp constantCoeff))
    (fun _ _ => (R.ev t ev v).2.2 _) (by
      obtain ⟨k₃, -, -, u, c₃, x₃, t₃, -⟩ := f
      obtain ⟨E₃, aux_sym_2174, w₃⟩ := aux_eq_lem_10663 κ.aux_lem_226 t₃ m
      obtain ⟨g, aux_sym_9945, rfl⟩ := e.fld_1150.aux_sym_9570 _ _ a ha c₃ t₃.1 _ _ _ _ _ _ h_step_41578 aux_sym_2174
      exact κ.mem_of_ring_hom_lem_24 j (mem_of_ring_hom_subring_lem e.K.subtype aux_sym_105 (fun _ _ => trivial) wf.2.1.1) ((aux_decl_336 h_step_41578 ((Matrix.mul_assoc _ _ _).trans
        (w₃.symm.trans w₀))).trans (aux_lem_207 _ _ _) ▸ mul_mem (mem_of_ring_hom_subring_lem e.K.subtype aux_sym_105 (fun _ _ => trivial) u) aux_sym_9945))
  obtain ⟨aux_sym_10625, aux_sym_2906⟩ := κ.aux_lem_20795 ha' R.pd n ty
  have h_step_46514 : (Y.map ev).map e.w.V.subtype ∈ aux_sym_5566.G e.H ⊤ ⊤ := κ.aux_mem_lem_419 aux_sym_6857 (of_ring_hom_lem_48 aux_sym_10625 _) (of_ring_hom_lem_48 aux_lem_28096 ev)
    (fun s s' => map_sub ev _ _ ▸ ideal_comap_le_of_ring_hom_lem ev (R.ev t ev v).1 (aux_sym_2906 s s') : ∀ s s', ev (Y s s') - ev ((1 : aux_sym_5046 _ _) s s') ∈ _)
    (by rw [Matrix.map_map, Matrix.map_one _ (by simp) (by simp)]; exact one_mem _)
  rw [q₁, show E' = g₂ * E from q₂, ← Matrix.mul_assoc, ← Matrix.smul_mul] at q
  have q := aux_decl_336 o q
  simp only [Matrix.map_mul] at q
  rw [show (((aux_sym_7757 r.φ₁ 𝔞.G 𝔞.Γ N).map i).map ev).map e.w.V.subtype = _ from q₃, mul_smul_comm, smul_mul_assoc, mul_smul_comm, two_mul] at q
  have h_step_18031 := κ.aux_mem_lem_419 aux_sym_6857 (of_ring_hom_lem_48 (aux_lem_28887 A') (e.ι.comp constantCoeff)) (of_ring_hom_lem_48 (aux_lem_28887 A') (ev.comp i)) (fun _ _ => aux_lem_33138 (R.ev t ev v).2.2 _)
    (κ.mem_of_ring_hom_lem_20 j m₃ (κ.mem_of_ring_hom_lem_20 j m₄ (κ.mem_of_ring_hom_lem_24 j h_step_46514 (smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 aux_decl_168.ne_zero)) q ▸ mul_mem m₁ m₂))))
  obtain ⟨φ, aux_sym_4565, A₀, B₀, G₁, fb, cm⟩ := of_ring_hom_lem_209 F' constantCoeff (aux_eq_lem_13834 r)
  have h_step_32304 := mem_of_ring_hom_subring_lem e.W.subtype (κ.aux_sym_8248 (.id _)) (A' := e.W.toSubring) (fun w _ => w.2) (κ.mem_of_ring_hom_lem_24 (.id _) (h := k'.map constantCoeff)
    (aux_sym_4711 _ (of_ring_hom_lem_48 (aux_lem_28887 A') constantCoeff).1 h_step_18031) (by rw [aux_lem_25977 (det_lem_27 A'), nonsing_inv_mul _ (det_lem_27 A₀)]; exact one_mem _))
  have wf := ring_hom_lem_19 b wf.2.2 N
  exact ⟨_, h_step_32304, aux_decl_667 B₀ _, mul_mem wf.1 (aux_sym_7642 h_step_32304), a', _, ⟨ha', ⟨W'.elim fun _ h => aux_sym_7285 h.1, m'.1⟩, Q, eq_refl, m', W'⟩, φ, G₁, aux_sym_4565, fb,
    aux_eq_lem_6549 wf.2.2 (ring_hom_eq_lem_65 r _ N ▸ cm)⟩
theorem aux_lem_1497 (h : 𝔞.aux_sym_6738 M P Q) {k} (m : k ∈ aux_sym_8795 D p (3 * M ^ 2)) : 𝔞.aux_sym_6738 M P (Q.aux_decl_212 k) :=
  let ⟨_, _, a, a', x, x', s, t, w⟩ := h; ⟨_, _, a, a', x, x', s, aux_lem_11999 t k, κ.aux_lem_13921 w m⟩
variable (exs : auxDef_7228 (rfl : coprimeDef = AuxNs3010 (h_step_10426 := _) (Sₜ := _) _) e) (f : aux_sym_2504 P 𝔞.h 𝔞.b) (m : P.a ∈ aux_sym_8795 D p 3) (c : M.Coprime p)
include exs f m c
theorem aux_lem_30891 : ∃ Q : aux_sym_3628 e, Q.a ∈ aux_sym_8795 D p 3 ∧ 𝔞.aux_sym_6738 M P Q := by
  obtain ⟨a, ha, x, E, o⟩ := e.fld_1150.cover _ _ (c.pow_left 2) (aux_lem_28932 f).1
  obtain ⟨x, -, rfl, -⟩ := κ.eq_of_coprime_lem_3 f (κ.aux_sym_4114 r N 𝔞).2.1 m c ha o
  obtain ⟨a', x', Q, s⟩ := exs r κ.aux_sym_6886 N 𝔞 P f m M c a ha x _ o
  exact ⟨Q, s.2.2.2.1, P, Q, a, a', x, x', eq_refl, eq_refl, s⟩
variable (m' : Q.a ∈ aux_sym_8795 D p 3)
include m'
theorem aux_decl_44 (c' : d.Coprime p) (h : 𝔞.aux_sym_6738 (M * d) P Q) {α α' θ} (k : aux_sym_10430 D D d α) (k' : aux_sym_10430 D D d α') (n : P'.a ∈ aux_sym_8795 D p 3)
    (n' : Q'.a ∈ aux_sym_8795 D p 3) (u : P'.y = aux_sym_79 α P.y ∧ P'.a = aux_sym_4055 p α * P.a * θ ∧ P'.E * aux_decl_38 α = P.E)
    (v : Q'.y = aux_sym_79 α' Q.y ∧ Q'.a = aux_sym_4055 p α' * Q.a * θ ∧ Q'.E * aux_decl_38 α' = Q.E) : 𝔞.aux_sym_6738 M P' Q' := by
  have cp := c.pow_left 2
  obtain ⟨b, hb, z, E, o⟩ := e.fld_1150.cover _ _ cp (e.aux_sym_2926 _ _ _ k (aux_lem_28932 f).1)
  obtain ⟨b', hb', z', E', o'⟩ := e.fld_1150.cover _ _ cp (e.aux_sym_2926 _ _ _ k' (aux_lem_18157 h).1)
  obtain ⟨a, ha, x, η, g, _, w, -, s⟩ := aux_sym_6318 (L := 3 * (M * d) ^ 2) hb (by ring) cp c' k ((aux_lem_28932 f).1.elim fun _ h => h.1) o
  obtain ⟨a', ha', x', η', g', _, w', -, s'⟩ := aux_sym_6318 (L := 3 * (M * d) ^ 2) hb' (by ring) cp c' k' ((aux_lem_18157 h).1.elim fun _ h => h.1) o'
  obtain ⟨x, x', -, -, t⟩ := κ.aux_sym_10689 exs (c.mul_left c') f h m m' ha ha' w w'
  exact ⟨_, _, b, b', _, _, eq_refl, eq_refl, κ.of_coprime_lem_5 t hb hb' c' (mul_pow M d 2).symm.dvd k k' s s' n n' u v⟩
theorem aux_lem_29907 {M₀} (l : M₀ ∣ M) (h : 𝔞.aux_sym_6738 M P Q) : 𝔞.aux_sym_6738 M₀ P Q := by
  obtain ⟨d, rfl⟩ := l
  have k : aux_sym_10430 D D d 1 := aux_lem_3587 (aux_lem_13786 c.coprime_mul_left)
  exact κ.aux_decl_44 (θ := 1) exs f m c.coprime_mul_right m' c.coprime_mul_left h k k m m' aux_eq_lem_13893 aux_eq_lem_13893
theorem aux_exists_lem_458 (h : 𝔞.aux_sym_6738 M P Q) : ∃ a a' x x', 𝔞.AuxNs57 (L := 3 * M ^ 2) a a' x x' P Q := by
  obtain ⟨a, ha, x, E, o⟩ := e.fld_1150.cover _ _ (c.pow_left 2) (aux_lem_28932 f).1
  obtain ⟨a', ha', x', E', o'⟩ := e.fld_1150.cover _ _ (c.pow_left 2) (aux_lem_18157 h).1
  obtain ⟨x, x', -, -, t⟩ := κ.aux_sym_10689 exs c f h m m' ha ha' o o'
  exact ⟨a, a', x, x', t⟩
theorem aux_lem_19327 (h : 𝔞.aux_sym_6738 M P Q) (n : Q'.a ∈ aux_sym_8795 D p 3) (h' : 𝔞.aux_sym_6738 M P Q') {γ} (u : γ ∈ D.aux_sym_5807 3) (y : Q'.y = aux_sym_79 (aux_sym_5088 γ) Q.y) :
    normDef_41 M (aux_sym_4055 p (aux_sym_5088 γ) * Q.a) Q'.a := by
  obtain ⟨a, a', x, x', s⟩ := κ.aux_exists_lem_458 exs f m c m' h
  obtain ⟨_, o⟩ := (aux_exists_lem_521 s).1
  obtain ⟨b, hb, z, E', o'⟩ := e.fld_1150.cover _ _ (c.pow_left 2) (aux_lem_18157 h').1
  obtain ⟨_, z, q, -, t⟩ := κ.aux_sym_10689 exs c f h' m n s.1 hb o o'
  obtain ⟨k, mk, t⟩ := κ.aux_lem_14513 (c.pow_left 2) s (aux_sym_5407 q ▸ t)
  obtain ⟨δ, v, y', w, -⟩ := aux_lem_26411 κ.aux_lem_226 t m' (aux_lem_15787 n (aux_mem_lem_2709 mk (dvd_mul_right _ _)))
  have := aux_decl_202 κ.aux_lem_226 (aux_lem_18157 h).1 (mul_mem (inv_mem u) v) (by
    rw [aux_lem_23664, aux_lem_12298, ← y', ← aux_lem_692]; exact (aux_eq_lem_1689 (aux_lem_11085 u)).symm.trans (congrArg _ y.symm))
  rw [aux_lem_23664, ← aux_lem_692] at this
  rw [aux_lem_18183 κ.aux_lem_226 (aux_lem_15787 (aux_mem_lem_113 u) m') n, right_inv_eq_right_inv (aux_eq_lem_14076 (aux_lem_11085 u)) this, ← w, aux_sym_3628.aux_decl_212, ← mul_assoc, aux_eq_lem_16587 κ.aux_lem_226 n.1, one_mul]
  exact aux_mem_lem_2709 mk ((dvd_pow_self M two_ne_zero).mul_left 3)
omit c
theorem aux_lem_566 (h : 𝔞.aux_sym_6738 1 P Q) (n : Q'.a ∈ aux_sym_8795 D p 3) (h' : 𝔞.aux_sym_6738 1 P Q') : ∃ k ∈ aux_sym_8795 D p 3, Eq Q (Q'.aux_decl_212 k) := by
  have c := Nat.coprime_one_left p
  obtain ⟨a, a', x, x', s⟩ := κ.aux_exists_lem_458 exs f m c m' h
  obtain ⟨_, o⟩ := (aux_exists_lem_521 s).1
  obtain ⟨b, hb, z, E', o'⟩ := e.fld_1150.cover _ _ (c.pow_left 2) (aux_lem_18157 h').1
  obtain ⟨_, z, q, -, t⟩ := κ.aux_sym_10689 exs c f h' m n s.1 hb o o'
  obtain rfl := aux_sym_5407 q
  obtain ⟨k, mk, t⟩ := κ.aux_lem_14513 (c.pow_left 2) s t
  exact ⟨k, aux_mem_lem_2709 mk (dvd_mul_right _ _), t⟩
omit m'
theorem aux_lem_29591 : ∃ Q : aux_sym_3628 e, Q.a ∈ aux_sym_8795 D p 3 ∧ ∀ M : ℕ, M.Coprime p → 𝔞.aux_sym_6738 M P Q := by
  obtain ⟨Q, m', h⟩ := κ.aux_lem_30891 exs f m (Nat.coprime_one_left p)
  have : ∀ M : ℕ, M.Coprime p → ∃ u ∈ aux_sym_8795 D p 3, 𝔞.aux_sym_6738 M P ⟨Q.y, u, Q.E⟩ := fun M c => by
    obtain ⟨Q', n, h'⟩ := κ.aux_lem_30891 exs f m c
    obtain ⟨k, mk, t⟩ := κ.aux_lem_566 exs f m n (κ.aux_lem_29907 exs f m c n (one_dvd M) h') m' h
    exact ⟨_, aux_lem_15787 m' mk, aux_lem_9574 h' eq_refl t⟩
  choose! u mu hu using this
  have g1 : aux_sym_5088 (1 : aux_sym_5527 D.n) = 1 := aux_sym_1308
  obtain ⟨a, ha⟩ := K.aux_decl_25 aux_decl_168 u fun M M' _ c l => by
    have c₀ := c.coprime_dvd_left l
    simpa only [g1, aux_eq_lem_7028, one_mul] using κ.aux_lem_19327 exs f m c₀ (mu M c₀) (hu M c₀) (mu M' c)
      (κ.aux_lem_29907 exs f m c (mu M' c) l (hu M' c)) (one_mem _) (by rw [g1, aux_lem_7875])
  have i := aux_lem_17792 κ.aux_lem_226 m
  have n := aux_lem_15787 (mem_of_coprime_lem_8 κ.aux_lem_226 (κ := a * P.a⁻¹) fun M c => by
    obtain ⟨_, _, _, _, -, -, -, -, _, _, _, _, -, -, -, -, _, _, -, ψ⟩ := κ.aux_exists_lem_458 exs f m c (mu M c) (hu M c)
    obtain ⟨α, k, t⟩ := aux_sym_5824 (fun z => r.aux_sym_3807.2.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.mem_span_singleton.2 z))) ψ
    exact ⟨α, k, aux_sym_2605.2 fun q => ((aux_sym_2605.1 t q).mono (aux_sym_7175 q ((dvd_pow_self M two_ne_zero).mul_left 3))).trans
      ((aux_sym_2605.1 (ha M (aux_lem_13786 c) c) q).aux_sym_828 (aux_lem_8454 (norm_nonneg _)) (norm_nonneg _) (aux_lem_12701 (mu M c)) (aux_lem_12701 i)),
      aux_mem_lem_2499 k t (aux_lem_15787 (mu M c) i)⟩) m
  rw [mul_assoc, aux_eq_lem_16587 κ.aux_lem_226 m.1, mul_one] at n
  refine ⟨⟨Q.y, a, Q.E⟩, n, fun M c => ?_⟩
  have c' := (aux_sym_10146 κ.aux_lem_226).mul_left (c.pow_left 2)
  have := κ.aux_lem_1497 (κ.aux_lem_29907 exs f m c' (mu _ c') ((dvd_pow_self M two_ne_zero).mul_left 3) (hu _ c'))
    ((aux_lem_18183 κ.aux_lem_226 n (mu _ c')).1 (aux_sym_2605.2 fun q => (aux_sym_2605.1 (ha _ (aux_lem_13786 c') c') q).symm))
  rwa [aux_sym_3628.aux_decl_212, ← mul_assoc, aux_eq_lem_4967 κ.aux_lem_226 (mu _ c').1, one_mul] at this
omit m
theorem tow (aux_sym_847 : auxDef_7228 (rfl : auxDef_715 = AuxNs3010 (h_step_10426 := _) (Sₜ := _) _) e) (aux_sym_6857 : localRingRingHomDef e) (aux_sym_4711 : AuxNs2621 e) (aux_sym_7974 : aux_sym_6224 e) :
    (∃ Q, 𝔞.AuxStruct23 P Q) ∧ ∀ Q Q', 𝔞.AuxStruct23 P Q → 𝔞.AuxStruct23 P Q' → Eq Q Q' := by
  obtain ⟨P', t, m⟩ := aux_mem_lem_2696 f
  have f' := aux_lem_2735 t f
  have c := Nat.coprime_one_left p
  refine ⟨?_, fun Q Q' s s' => ?_⟩
  · obtain ⟨Q, n, h⟩ := κ.aux_lem_29591 exs f' m
    obtain ⟨a, a', x, x', s⟩ := κ.aux_exists_lem_458 exs f' m c n (h 1 c)
    exact ⟨Q, f, κ.aux_lem_13495 aux_sym_847 aux_sym_6857 aux_sym_4711 aux_sym_7974 f' (a := a) (a' := a') s, fun M c => aux_lem_9574 (h M c) (aux_lem_8412 t) eq_refl⟩
  obtain ⟨T, u, n⟩ := aux_mem_lem_2696 s.2.1
  obtain ⟨T', u', n'⟩ := aux_mem_lem_2696 s'.2.1
  obtain ⟨k, mk, v⟩ := κ.aux_lem_566 exs f' m n (aux_lem_9574 (s.2.2 1 c) t u) n' (aux_lem_9574 (s'.2.2 1 c) t u')
  obtain ⟨γ, g, y, -, w⟩ := aux_lem_26411 κ.aux_lem_226 v n (aux_lem_15787 n' mk)
  exact aux_lem_291 u (aux_lem_291 (aux_lem_833 (Q := T') g ⟨y, (eq_of_prime_lem_114 aux_decl_168 κ.aux_lem_226 fun M l => κ.aux_lem_19327 exs f' m l.2.2 n (aux_lem_9574 (s.2.2 M l.2.2) t u) n'
    (aux_lem_9574 (s'.2.2 M l.2.2) t u') g y).symm, w⟩) (aux_lem_8412 u'))
omit f
theorem of_coprime_lem_11 (red : auxDef_7228 (rfl : auxDef_6625 = AuxNs3010 (h_step_10426 := _) (Sₜ := _) _) e) (aux_sym_847 : auxDef_7228 (rfl : auxDef_715 = AuxNs3010 (h_step_10426 := _) (Sₜ := _) _) e) (gi : e.aux_sym_6952 ⊆ aux_sym_2902 D p)
    (aux_sym_1319 : ∀ a ∈ aux_sym_2902 D p, ∃ d α, Nat.Coprime d p ∧ aux_sym_10430 D D d α ∧ (aux_sym_4055 p α)⁻¹ * a ∈ aux_sym_8795 D p 3) (s : 𝔞.AuxStruct23 P Q) {θ} (u : θ ∈ e.aux_sym_6952) :
    𝔞.AuxStruct23 (P.aux_decl_212 θ) (Q.aux_decl_212 θ) := ⟨κ.aux_lem_29018 red aux_sym_847 s.1 u, κ.aux_lem_29018 red aux_sym_847 s.2.1 u, fun M c => by
  obtain ⟨P', t, m⟩ := aux_mem_lem_2696 s.1
  obtain ⟨Q', t', m'⟩ := aux_mem_lem_2696 s.2.1
  obtain ⟨d, α, c₁, k, n⟩ := aux_sym_1319 _ (aux_mem_lem_2510 m.1 (gi u))
  obtain ⟨d', α', c₂, k', n'⟩ := aux_sym_1319 _ (aux_mem_lem_2510 m'.1 (gi u))
  rw [aux_eq_lem_13502 k] at n
  rw [aux_eq_lem_13502 k'] at n'
  have c₃ := c₁.mul_left c₂
  have l := aux_lem_17577 (aux_lem_33225 k) k'.1
  have l' := mul_comm d' d ▸ aux_lem_17577 (aux_lem_33225 k') k.1
  exact aux_lem_9574 (κ.aux_decl_44 (P' := aux_sym_192 _ (P'.aux_decl_212 θ)) (Q' := aux_sym_192 _ (Q'.aux_decl_212 θ)) exs (aux_lem_2735 t s.1) m c m' c₃ (aux_lem_9574 (s.2.2 _ (c.mul_left c₃)) t t')
    l l' n n' ⟨rfl, (mul_assoc _ _ _).symm, aux_eq_lem_5829 l⟩ ⟨rfl, (mul_assoc _ _ _).symm, aux_eq_lem_5829 l'⟩)
    (aux_lem_8412 (aux_lem_291 (aux_lem_11999 t θ) (aux_lem_25298 l c₃))) (aux_lem_8412 (aux_lem_291 (aux_lem_11999 t' θ) (aux_lem_25298 l' c₃)))⟩
end AuxNs4736
theorem aux_lem_16027 (k : AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 10)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun e => aux_decl_714 e → AuxNs4736 e) (exs : coprimeDef) (aux_sym_847 : auxDef_715) (aux_sym_6857 : AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 3)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) localRingRingHomDef) (aux_sym_4711 : AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 5)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) AuxNs2621) (aux_sym_7974 : AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 7)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) aux_sym_6224) : auxDef_6225 := aux_sym_6671.aux_sym_4504.AuxNs4825.up (
  (k.aux_decl_400 (AuxNs3010.aux_decl_400 exs (AuxNs3010.aux_decl_400 aux_sym_847 (aux_sym_6857.aux_decl_400 (aux_sym_4711.aux_decl_400 aux_sym_7974))))).mono fun _ ⟨κ, a, b, c, d, g⟩ _ aux_sym_6886 _ _ _ f => (κ aux_sym_6886).tow a f b c d g)
theorem aux_lem_19478 (k : AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 10)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun e => aux_decl_714 e → AuxNs4736 e) (exs : coprimeDef) (red : auxDef_6625) (aux_sym_847 : auxDef_715) (grp : coprimeDef_27) : auxDef_6333 := aux_sym_6671.aux_sym_4504.AuxNs4825.up (
  (k.aux_decl_400 (AuxNs3010.aux_decl_400 exs (AuxNs3010.aux_decl_400 red (AuxNs3010.aux_decl_400 aux_sym_847 (exists_of_prime_lem_7 grp))))).mono fun _ ⟨κ, a, b, c, _, g⟩ _ aux_sym_6886 _ _ _ _ s =>
    ⟨fun _ => (κ aux_sym_6886).of_coprime_lem_11 a b c g.2.1 (fun a h => (g.2.2.1 a h).2) s, fun _ => aux_eq_lem_1043 (κ aux_sym_6886).toAuxStruct224 c s⟩)
end aux_sym_6671.aux_sym_4504.X
