-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Passage

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Retained

theorem transfer {d : ℕ} (hd : 2 ≤ d) (count : BaseCount d) (heat : BaseHeat d)
    (stab : Stability.Bound d) (fill : Filler.Bound d) (ext : Extraction.Bound d) :
    Balance.Transfer d := by
  obtain ⟨b,hb,hi⟩ := count
  obtain ⟨K,hK,hcost⟩ := heat
  obtain ⟨c,C,hc,hC,hF⟩ := fill
  obtain ⟨a,H,ha,hH,hS⟩ := stab.zero
  obtain ⟨A,hA,hE⟩ := Extraction.finite ext
  obtain ⟨r₀,hr₀,hR⟩ := heat_rate_scale d hd
  have hL := L_pos d
  refine ⟨b,c,fieldK d C K,a*r₀/L d,heatK d H a K,3*A/L d,
    hb,hc,fieldK_pos d hC hK,by positivity,heatK_pos d hH ha hK,by positivity,?_⟩
  intro n r U B ρ α hconf k hk hbase e he ζ hζ hζ'
  obtain ⟨hdim,R,m,hRpos,hTop,hP,hρ⟩ := hconf.seq
  let q := (1+ζ)*k
  have hq : 0 < q := by unfold q; positivity
  have hq' : q ≤ (3/2)*k := mul_le_mul_of_nonneg_right (by linarith) hk.le
  have hb' (hr : r = 1) (E : ℝ) (hE : 0 < E) (hE' : E ≤ q^2) : polyaAt B E := by
    apply hbase hr E hE
    nlinarith [mul_self_le_mul_self hq.le hq']
  have hbaseV := vol_pos hconf.base_op hconf.base_bd hconf.base_ne
  have hh := hi hdim hconf.free B hconf.base_op hconf.base_bd hconf.base_ne q hq hb'
  have hu := hcost hdim hconf.free B hconf.base_op hconf.base_bd hconf.base_ne q hq
  have hlim := product_density_limit hdim hconf.base_op hconf.base_bd hRpos hρ
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) hconf.density.1
  have hρ3 : ρ < 3 := hconf.density.2.trans_lt (by norm_num)
  refine ⟨baseDeficit B q, ?_⟩
  refine pass (n := n) hlim (base_nonneg B hq) (by intro hn; simp [baseDeficit,hn]) hζ ?_
  intro ε hε
  filter_upwards [hTop.eventually (hh ε hε), hTop.eventually (hu ε hε),
      hlim.eventually (lt_mem_nhds hρ0),hlim.eventually (gt_mem_nhds hρ3)] with j hji hju hjp hjb
  obtain ⟨P,hcopies,hα⟩ := hP j
  obtain ⟨hop,hbd,hvol⟩ := box_data hdim hconf.base_op hconf.base_bd (hRpos j)
  have hV : 0 < vol (boxIn hdim B (R j)) := hvol.symm ▸ (mul_pos (pow_pos (hRpos j) r) hbaseV)
  have htot : 0 < totVol P := by
    rw [hcopies.total hconf.op]
    simpa only [zero_mul] using (lt_div_iff₀ hV).mp hjp
  have hinc : avg (boxIn hdim B (R j)) (boxIn hdim B (R j)) q ≤
      1-b*baseDeficit B q+ε := by
    rw [avg,count_dilate (by omega) hop hbd hq,mul_one,Boxes.vol_scale _ hq]
    exact hji
  exact approximation hd hF hC hS ha hH hR hA hE hK (base_nonneg B hq) hε
    hk hζ hζ' rfl hρ0.le hconf.op hconf.bd hconf.ne hop hbd hV
    hcopies (hα htot) hjp hjb.le e he hinc hju

end Retained
end Packing
